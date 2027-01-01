/- Context (true and complete): mathematical physics (proton decay in M-theory on G2 manifolds), in
Lean 4. Nothing here concerns cryptography or security. The energy of maps from `ℝ³` to the
hyperbolic plane. -/
import Geomlib.Analysis.DivergenceLipschitz
import Geomlib.Analysis.HorocyclicMidpoint
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The energy of maps from `ℝ³` to the hyperbolic plane

Near a zero of the Higgs field with small gradient the potential `K(X)` of a charged field is the
lowest energy of a map `(w, ξ)` from `ℝ³` to the plane with the metric `dw² + X e^{2w} dξ²`,
relative to a harmonic background `w₀`. The competitors are `w = w₀ + u`, `ξ = refXi + η` with
Lipschitz functions `u`, `η` of compact support. No minimiser is used; every statement is on
competitors whose energy is almost the lowest.

* `energy_ge_of_almost_min`: the energy grows with the square of the distance from an almost
  minimiser, because the curvature of the plane is negative.
* `inner_le_of_almost_min`, `gradNorm_ge_of_almost_min`: an almost best `u` is almost subharmonic.
* `exists_le_harmonicK`: `K(X) ≥ K_X(0) X - C X²`. The segment from the reference map to a
  competitor reduces this to an inequality of the type of Hardy for the distance function.
-/

open MeasureTheory Set Filter Real InnerProductSpace
open scoped Topology NNReal

noncomputable section

namespace Proton

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The background `w₀ = ((m₁ + m₂) z² - m₁ x² - m₂ y²) / 2`, a harmonic function. -/
def higgsW (m₁ m₂ : ℝ) (x : E3) : ℝ :=
  ((m₁ + m₂) * x 2 ^ 2 - m₁ * x 0 ^ 2 - m₂ * x 1 ^ 2) / 2

/-- The reference function `ξ`, a multiple of the error function of `z`, with the limits `±1/2` for
`z → ±∞`. It is the solution for `u = 0`. -/
def refXi (m₁ m₂ : ℝ) (x : E3) : ℝ :=
  √((m₁ + m₂) / π) * ∫ s in (0 : ℝ)..x 2, rexp (-(m₁ + m₂) * s ^ 2)

/-- A competitor: `w = w₀ + u` and `ξ = refXi + η` with Lipschitz functions `u`, `η` of compact
support. -/
structure Competitor where
  /-- the function `w - w₀` -/
  u : E3 → ℝ
  /-- the function `ξ - refXi` -/
  η : E3 → ℝ
  lip_u : ∃ c, LipschitzWith c u
  lip_η : ∃ c, LipschitzWith c η
  supp_u : HasCompactSupport u
  supp_η : HasCompactSupport η

/-- `½ ∫ |∇u|²`. -/
def energyU (v : Competitor) : ℝ := (∫ x, ‖fderiv ℝ v.u x‖ ^ 2) / 2

/-- `½ ∫ e^{2w} |∇ξ|²`, `w = w₀ + u`. -/
def energyXi (m₁ m₂ : ℝ) (v : Competitor) : ℝ :=
  (∫ x, rexp (2 * (higgsW m₁ m₂ x + v.u x)) *
    ‖fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x‖ ^ 2) / 2

/-- `K(X)`: the lowest energy of a map to the hyperbolic plane with the metric
`dw² + X e^{2w} dξ²`, relative to the background. -/
def harmonicK (m₁ m₂ X : ℝ) : ℝ := ⨅ v : Competitor, energyU v + X * energyXi m₁ m₂ v

/-- `K_X(0)`. -/
def slopeZero (m₁ m₂ : ℝ) : ℝ := √π / 2 * √((m₁ + m₂) / (m₁ * m₂))

/-- `cosh` of the distance of `(a, s)` and `(b, t)` for the metric `dw² + X e^{2w} dξ²`. -/
def coshDist (X a s b t : ℝ) : ℝ := cosh (a - b) + X * rexp (a + b) * (s - t) ^ 2 / 2

/-- The distance of two competitors. -/
def distOf (m₁ m₂ X : ℝ) (v v' : Competitor) (x : E3) : ℝ :=
  arcosh (coshDist X (higgsW m₁ m₂ x + v.u x) (refXi m₁ m₂ x + v.η x)
    (higgsW m₁ m₂ x + v'.u x) (refXi m₁ m₂ x + v'.η x))

variable {m₁ m₂ : ℝ}

/-! ### The background and the reference function -/

/-- The coordinate `x i` as a linear form. -/
private abbrev co (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem hasFDerivAt_co (i : Fin 3) (x : E3) : HasFDerivAt (fun y : E3 => y i) (co i) x :=
  (co i).hasFDerivAt

private theorem hasFDerivAt_higgsW (x : E3) : HasFDerivAt (higgsW m₁ m₂)
    (((m₁ + m₂) * x 2) • co 2 - (m₁ * x 0) • co 0 - (m₂ * x 1) • co 1) x := by
  have h := ((((hasFDerivAt_co 2 x).pow 2).const_mul (m₁ + m₂)).sub
    (((hasFDerivAt_co 0 x).pow 2).const_mul m₁)).sub (((hasFDerivAt_co 1 x).pow 2).const_mul m₂)
  refine ((h.mul_const (2⁻¹ : ℝ)).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
  · ext v
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · simp only [higgsW, Pi.sub_apply]
    ring

private theorem contDiff_higgsW : ContDiff ℝ 1 (higgsW m₁ m₂) := by
  unfold higgsW
  fun_prop

private theorem hasFDerivAt_refXi (x : E3) : HasFDerivAt (refXi m₁ m₂)
    ((√((m₁ + m₂) / π) * rexp (-(m₁ + m₂) * x 2 ^ 2)) • co 2) x := by
  have h1 : Continuous fun s : ℝ => rexp (-(m₁ + m₂) * s ^ 2) := by fun_prop
  have h2 : HasDerivAt (fun z => √((m₁ + m₂) / π) * ∫ s in (0 : ℝ)..z, rexp (-(m₁ + m₂) * s ^ 2))
      (√((m₁ + m₂) / π) * rexp (-(m₁ + m₂) * x 2 ^ 2)) (x 2) :=
    (intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable _ _)
      (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt).const_mul _
  exact (h2.comp_hasFDerivAt x (hasFDerivAt_co 2 x) :)

private theorem norm_co_le (i : Fin 3) : ‖co i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using PiLp.norm_apply_le v i

private theorem norm_co (i : Fin 3) : ‖co i‖ = 1 := by
  refine le_antisymm (norm_co_le i) ?_
  have h := (co i).le_opNorm (EuclideanSpace.single i 1)
  simpa using h

private theorem exists_lipschitzWith_refXi (h : 0 ≤ m₁ + m₂) :
    ∃ c, LipschitzWith c (refXi m₁ m₂) := by
  refine ⟨(√((m₁ + m₂) / π)).toNNReal, lipschitzWith_of_nnNorm_fderiv_le
    (fun x => (hasFDerivAt_refXi x).differentiableAt) fun x => ?_⟩
  rw [(hasFDerivAt_refXi x).fderiv, ← NNReal.coe_le_coe, coe_nnNorm, norm_smul, norm_co, mul_one,
    Real.coe_toNNReal _ (sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (sqrt_nonneg _) (exp_le_one_iff.2 ?_)
  nlinarith [sq_nonneg (x 2)]

/-- The energy density of the reference map, a Gauss function. -/
def gaussG (m₁ m₂ : ℝ) (x : E3) : ℝ :=
  (m₁ + m₂) / π * rexp (-(m₁ * x 0 ^ 2 + m₂ * x 1 ^ 2 + (m₁ + m₂) * x 2 ^ 2))

private theorem density_ref (h : 0 ≤ m₁ + m₂) (x : E3) :
    rexp (2 * higgsW m₁ m₂ x) * ‖fderiv ℝ (refXi m₁ m₂) x‖ ^ 2 = gaussG m₁ m₂ x := by
  rw [(hasFDerivAt_refXi x).fderiv, norm_smul, norm_co, mul_one, Real.norm_eq_abs, sq_abs, mul_pow,
    sq_sqrt (by positivity), gaussG, mul_left_comm, ← exp_natCast_mul, ← exp_add]
  congr 2
  rw [higgsW]
  push_cast
  ring

private theorem gaussG_eq_prod (x : E3) : gaussG m₁ m₂ x = (m₁ + m₂) / π *
    ∏ i, (![fun s => rexp (-m₁ * s ^ 2), fun s => rexp (-m₂ * s ^ 2),
      fun s => rexp (-(m₁ + m₂) * s ^ 2)] : Fin 3 → ℝ → ℝ) i (x i) := by
  simp only [gaussG, Fin.prod_univ_three, Matrix.cons_val]
  rw [← exp_add, ← exp_add]
  congr 2
  ring

theorem integrable_gaussG (h₁ : 0 < m₁) (h₂ : 0 < m₂) : Integrable (gaussG m₁ m₂) := by
  have h3 : Integrable fun y : Fin 3 → ℝ =>
      ∏ i, (![fun s => rexp (-m₁ * s ^ 2), fun s => rexp (-m₂ * s ^ 2),
        fun s => rexp (-(m₁ + m₂) * s ^ 2)] : Fin 3 → ℝ → ℝ) i (y i) := by
    refine Integrable.fintype_prod fun i => ?_
    fin_cases i
    · exact integrable_exp_neg_mul_sq h₁
    · exact integrable_exp_neg_mul_sq h₂
    · exact integrable_exp_neg_mul_sq (add_pos h₁ h₂)
  have h4 := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integrable_comp
    h3.aestronglyMeasurable).2 h3
  exact (h4.const_mul ((m₁ + m₂) / π)).congr (.of_forall fun x => (gaussG_eq_prod x).symm)

/-- The integral of the energy density of the reference map. -/
theorem integral_gaussG (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    ∫ x, gaussG m₁ m₂ x = 2 * slopeZero m₁ m₂ := by
  simp only [gaussG_eq_prod]
  rw [integral_const_mul]
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.measurableEmbedding _) fun y : Fin 3 → ℝ =>
      ∏ i, (![fun s => rexp (-m₁ * s ^ 2), fun s => rexp (-m₂ * s ^ 2),
        fun s => rexp (-(m₁ + m₂) * s ^ 2)] : Fin 3 → ℝ → ℝ) i (y i)
  refine (congrArg _ h3).trans ?_
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [Fin.prod_univ_three, Matrix.cons_val, integral_gaussian]
  have h4 : 0 < m₁ + m₂ := add_pos h₁ h₂
  rw [slopeZero, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
  have h5 : 2 * (√π / 2 * √((m₁ + m₂) / (m₁ * m₂))) = √(π * ((m₁ + m₂) / (m₁ * m₂))) := by
    rw [sqrt_mul pi_pos.le]
    ring
  rw [h5]
  have h6 : (m₁ + m₂) / π = √(((m₁ + m₂) / π) ^ 2) := (sqrt_sq (by positivity)).symm
  rw [h6, ← sqrt_mul (by positivity)]
  congr 1
  field_simp

/-! ### Lipschitz functions with compact support -/

section Lipschitz

variable {φ ψ : E3 → ℝ}

private theorem fderiv_eq_zero_of_notMem {x : E3} (hx : x ∉ tsupport φ) : fderiv ℝ φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)

private theorem integrable_norm_sq_fderiv (h : ∃ c, LipschitzWith c φ) (hc : HasCompactSupport φ) :
    Integrable fun x => ‖fderiv ℝ φ x‖ ^ 2 := by
  obtain ⟨c, hφ⟩ := h
  have h1 : IntegrableOn (fun x => ‖fderiv ℝ φ x‖ ^ 2) (tsupport φ) := by
    refine Integrable.mono' (g := fun _ => (c : ℝ) ^ 2)
      (integrableOn_const hc.isCompact.measure_lt_top.ne)
      ((measurable_fderiv ℝ φ).norm.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_pow, norm_norm]
    gcongr
    exact norm_fderiv_le_of_lipschitz ℝ hφ
  refine (integrableOn_univ).1 (h1.of_forall_sdiff_eq_zero MeasurableSet.univ fun x hx => ?_)
  rw [fderiv_eq_zero_of_notMem hx.2, norm_zero, zero_pow two_ne_zero]

private theorem ae_differentiableAt (h : LocallyLipschitz φ) :
    ∀ᵐ x, DifferentiableAt ℝ φ x := by
  filter_upwards [LocallyLipschitzOn.ae_differentiableAt (μ := volume) isOpen_univ
    h.locallyLipschitzOn] with x hx using hx (mem_univ x)

private theorem exists_lipschitzWith (h : LocallyLipschitz φ) (hc : HasCompactSupport φ) :
    ∃ c, LipschitzWith c φ :=
  exists_lipschitzWith_of_tsupport_subset isOpen_univ h.locallyLipschitzOn hc (subset_univ _)

private theorem integrable_fderiv_apply (h : ∃ c, LipschitzWith c φ) (hc : HasCompactSupport φ)
    {Y : E3 → E3} (hY : Continuous Y) : Integrable fun x => fderiv ℝ φ x (Y x) := by
  obtain ⟨c, hφ⟩ := h
  exact integrableOn_univ.1
    (hφ.integrableOn_fderiv_apply volume hc isOpen_univ (subset_univ _) hY.continuousOn)

private theorem integral_fderiv_apply (h : ∃ c, LipschitzWith c φ) (hc : HasCompactSupport φ)
    {Y : E3 → E3} (hY : ContDiff ℝ 1 Y) :
    ∫ x, fderiv ℝ φ x (Y x) = -∫ x, φ x * LinearMap.trace ℝ E3 (fderiv ℝ Y x) := by
  obtain ⟨c, hφ⟩ := h
  simpa using hφ.integral_fderiv_apply_eq volume hc isOpen_univ (subset_univ _) hY.contDiffOn

/-- The square of the norm of a sum of two linear forms. -/
private theorem norm_add_sq_form (p q : E3 →L[ℝ] ℝ) {y : E3} (hy : ∀ v, q v = inner ℝ y v) :
    ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + 2 * p y + ‖q‖ ^ 2 := by
  have h1 : q = toDual ℝ E3 y := by
    ext v
    rw [hy, toDual_apply_apply]
  have h2 : p = toDual ℝ E3 ((toDual ℝ E3).symm p) := ((toDual ℝ E3).apply_symm_apply p).symm
  have h3 : p y = inner ℝ ((toDual ℝ E3).symm p) y := toDual_symm_apply.symm
  rw [h3]
  conv_lhs => rw [h1, h2, ← map_add, LinearIsometryEquiv.norm_map, norm_add_sq_real]
  rw [h1, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

end Lipschitz

/-! ### The background is harmonic -/

/-- The gradient of the background, a linear map. -/
private def gradW (m₁ m₂ : ℝ) : E3 →L[ℝ] E3 :=
  (-m₁) • (co 0).smulRight (EuclideanSpace.single 0 1) +
    (-m₂) • (co 1).smulRight (EuclideanSpace.single 1 1) +
    (m₁ + m₂) • (co 2).smulRight (EuclideanSpace.single 2 1)

private theorem trace_smulRight_single (p : E3 →L[ℝ] ℝ) (e : E3) :
    LinearMap.trace ℝ E3 (p.smulRight e : E3 →L[ℝ] E3) = p e :=
  LinearMap.trace_smulRight (p : E3 →ₗ[ℝ] ℝ) e

private theorem fderiv_higgsW_apply (x v : E3) :
    fderiv ℝ (higgsW m₁ m₂) x v = inner ℝ (gradW m₁ m₂ x) v := by
  rw [(hasFDerivAt_higgsW x).fderiv]
  simp [gradW, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
  ring

private theorem integral_fderiv_gradW {φ : E3 → ℝ} (h : ∃ c, LipschitzWith c φ)
    (hc : HasCompactSupport φ) : ∫ x, fderiv ℝ φ x (gradW m₁ m₂ x) = 0 := by
  rw [integral_fderiv_apply h hc (gradW m₁ m₂).contDiff]
  have h1 : LinearMap.trace ℝ E3 (gradW m₁ m₂) = 0 := by
    rw [gradW]
    push_cast
    rw [map_add, map_add, map_smul, map_smul, map_smul, trace_smulRight_single,
      trace_smulRight_single, trace_smulRight_single]
    simp
    ring
  simp [h1]

/-! ### The energy as an integral -/

/-- The coordinate `w = w₀ + u` of a competitor. -/
private def wF (m₁ m₂ : ℝ) (v : Competitor) (x : E3) : ℝ := higgsW m₁ m₂ x + v.u x

/-- The coordinate `ξ = refXi + η` of a competitor. -/
private def xF (m₁ m₂ : ℝ) (v : Competitor) (x : E3) : ℝ := refXi m₁ m₂ x + v.η x

private theorem locallyLipschitz_wF (v : Competitor) : LocallyLipschitz (wF m₁ m₂ v) := by
  obtain ⟨c, hc⟩ := v.lip_u
  exact (((contDiff_fst.add contDiff_snd : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 + p.2)
    ).locallyLipschitz.comp (contDiff_higgsW.locallyLipschitz.prodMk hc.locallyLipschitz) :)

private theorem exists_lipschitzWith_xF (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v : Competitor) :
    ∃ c, LipschitzWith c (xF m₁ m₂ v) := by
  obtain ⟨c, hc⟩ := exists_lipschitzWith_refXi (add_pos h₁ h₂).le
  obtain ⟨c', hc'⟩ := v.lip_η
  exact ⟨c + c', hc.add hc'⟩

private theorem locallyLipschitz_xF (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v : Competitor) :
    LocallyLipschitz (xF m₁ m₂ v) :=
  (exists_lipschitzWith_xF h₁ h₂ v).choose_spec.locallyLipschitz

/-- The second part of the energy of a competitor is finite. -/
theorem integrable_energyXi (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v : Competitor) :
    Integrable fun x => rexp (2 * (higgsW m₁ m₂ x + v.u x)) *
      ‖fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x‖ ^ 2 := by
  obtain ⟨c, hc⟩ := exists_lipschitzWith_xF h₁ h₂ v
  have hcw : Continuous fun x => rexp (2 * (higgsW m₁ m₂ x + v.u x)) :=
    continuous_exp.comp (continuous_const.mul (locallyLipschitz_wF v).continuous)
  have hm : Measurable fun x => rexp (2 * (higgsW m₁ m₂ x + v.u x)) *
      ‖fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x‖ ^ 2 :=
    hcw.measurable.mul ((measurable_fderiv ℝ _).norm.pow_const 2)
  set K := tsupport v.u ∪ tsupport v.η with hK
  have hKc : IsCompact K := v.supp_u.isCompact.union v.supp_η.isCompact
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  -- a bounded function on the compact set `K`
  have h3 : IntegrableOn (fun x => rexp (2 * (higgsW m₁ m₂ x + v.u x)) *
      ‖fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x‖ ^ 2) K := by
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcw.continuousOn
    refine Integrable.mono' (g := fun _ => B * (c : ℝ) ^ 2)
      (integrableOn_const hKc.measure_lt_top.ne) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hKm] with x hx
    rw [norm_mul, norm_pow, norm_norm]
    have h4 : ‖fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x‖ ≤ c := norm_fderiv_le_of_lipschitz ℝ hc
    exact mul_le_mul (hB x hx) (by gcongr) (by positivity) ((norm_nonneg _).trans (hB x hx))
  -- outside of `K` the Gauss function
  have h4 : IntegrableOn (fun x => rexp (2 * (higgsW m₁ m₂ x + v.u x)) *
      ‖fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x‖ ^ 2) Kᶜ := by
    refine ((integrable_gaussG h₁ h₂).integrableOn (s := Kᶜ)).congr_fun (fun x hx => ?_) hKm.compl
    have hx' : x ∉ tsupport v.u ∧ x ∉ tsupport v.η := by simpa [hK] using hx
    have h5 : (fun y => refXi m₁ m₂ y + v.η y) =ᶠ[𝓝 x] refXi m₁ m₂ := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'.2] with y hy
      simp [hy]
    rw [h5.fderiv_eq, image_eq_zero_of_notMem_tsupport hx'.1, add_zero,
      density_ref (add_pos h₁ h₂).le]
  have h5 := h3.union h4
  rwa [union_compl_self, integrableOn_univ] at h5

/-- The energy of the reference map. -/
theorem energyXi_ref (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v : Competitor) (hu : v.u = 0) (hη : v.η = 0) :
    energyXi m₁ m₂ v = slopeZero m₁ m₂ := by
  rw [energyXi, hu, hη]
  simp only [Pi.zero_apply, add_zero]
  have h3 : (fun y => refXi m₁ m₂ y) = refXi m₁ m₂ := rfl
  simp only [h3, density_ref (add_pos h₁ h₂).le, integral_gaussG h₁ h₂]
  ring

theorem energyU_nonneg (v : Competitor) : 0 ≤ energyU v :=
  div_nonneg (integral_nonneg fun _ => by positivity) zero_le_two

theorem energyXi_nonneg (v : Competitor) : 0 ≤ energyXi m₁ m₂ v :=
  div_nonneg (integral_nonneg fun _ => by positivity) zero_le_two

/-- The energy density of a competitor, minus the density of the background. -/
private def density (m₁ m₂ X : ℝ) (v : Competitor) (x : E3) : ℝ :=
  ‖fderiv ℝ (wF m₁ m₂ v) x‖ ^ 2 - ‖fderiv ℝ (higgsW m₁ m₂) x‖ ^ 2 +
    X * (rexp (2 * wF m₁ m₂ v x) * ‖fderiv ℝ (xF m₁ m₂ v) x‖ ^ 2)

private theorem density_ae (X : ℝ) (v : Competitor) : density m₁ m₂ X v =ᵐ[volume] fun x =>
    2 * fderiv ℝ v.u x (gradW m₁ m₂ x) + ‖fderiv ℝ v.u x‖ ^ 2 +
      X * (rexp (2 * (higgsW m₁ m₂ x + v.u x)) *
        ‖fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x‖ ^ 2) := by
  obtain ⟨c, hc⟩ := v.lip_u
  filter_upwards [ae_differentiableAt hc.locallyLipschitz] with x hx
  have h1 : fderiv ℝ (wF m₁ m₂ v) x = fderiv ℝ v.u x + fderiv ℝ (higgsW m₁ m₂) x := by
    rw [add_comm]
    exact fderiv_fun_add (hasFDerivAt_higgsW x).differentiableAt hx
  have h2 : fderiv ℝ (xF m₁ m₂ v) x = fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x := rfl
  rw [density, h1, norm_add_sq_form _ _ (fderiv_higgsW_apply x), h2, wF]
  ring

private theorem integrable_density (h₁ : 0 < m₁) (h₂ : 0 < m₂) (X : ℝ) (v : Competitor) :
    Integrable (density m₁ m₂ X v) :=
  ((((integrable_fderiv_apply v.lip_u v.supp_u (gradW m₁ m₂).continuous).const_mul 2).add
    (integrable_norm_sq_fderiv v.lip_u v.supp_u)).add
      ((integrable_energyXi h₁ h₂ v).const_mul X)).congr (density_ae X v).symm

private theorem integral_add_three {f g h : E3 → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) :
    ∫ x, (f x + g x + h x) = (∫ x, f x) + (∫ x, g x) + ∫ x, h x := by
  rw [← integral_add hf hg]
  exact integral_add (hf.add hg) hh

/-- The energy is the integral of its density, because the background is harmonic. -/
private theorem integral_density (h₁ : 0 < m₁) (h₂ : 0 < m₂) (X : ℝ) (v : Competitor) :
    ∫ x, density m₁ m₂ X v x = 2 * (energyU v + X * energyXi m₁ m₂ v) := by
  have i1 := (integrable_fderiv_apply v.lip_u v.supp_u (gradW m₁ m₂).continuous).const_mul 2
  have i2 := integrable_norm_sq_fderiv v.lip_u v.supp_u
  have i3 := (integrable_energyXi h₁ h₂ v).const_mul X
  rw [integral_congr_ae (density_ae X v), integral_add_three i1 i2 i3,
    integral_const_mul, integral_const_mul, integral_fderiv_gradW v.lip_u v.supp_u, energyU,
    energyXi]
  ring

/-! ### Distance and midpoint of two competitors -/

section Mid

variable {X : ℝ}

private theorem distOf_eq (X : ℝ) (v v' : Competitor) (x : E3) : distOf m₁ m₂ X v v' x =
    Horocyclic.dist X (wF m₁ m₂ v x) (xF m₁ m₂ v x) (wF m₁ m₂ v' x) (xF m₁ m₂ v' x) := rfl

private theorem wF_eq {v v' : Competitor} {x : E3} (h : x ∉ tsupport v.u) (h' : x ∉ tsupport v'.u) :
    wF m₁ m₂ v x = wF m₁ m₂ v' x := by
  rw [wF, wF, image_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h']

private theorem xF_eq {v v' : Competitor} {x : E3} (h : x ∉ tsupport v.η) (h' : x ∉ tsupport v'.η) :
    xF m₁ m₂ v x = xF m₁ m₂ v' x := by
  rw [xF, xF, image_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h']

private theorem isCompact_supports (v v' : Competitor) :
    IsCompact (tsupport v.u ∪ tsupport v.η ∪ (tsupport v'.u ∪ tsupport v'.η)) :=
  (v.supp_u.isCompact.union v.supp_η.isCompact).union (v'.supp_u.isCompact.union
    v'.supp_η.isCompact)

theorem distOf_nonneg (hX : 0 ≤ X) (v v' : Competitor) (x : E3) : 0 ≤ distOf m₁ m₂ X v v' x :=
  Horocyclic.dist_nonneg hX _ _ _ _

/-- The distance of two competitors is at least the difference of the functions `u`. -/
theorem abs_sub_le_distOf (hX : 0 ≤ X) (v v' : Competitor) (x : E3) :
    |v.u x - v'.u x| ≤ distOf m₁ m₂ X v v' x := by
  have h := Horocyclic.abs_sub_le_dist hX (wF m₁ m₂ v x) (xF m₁ m₂ v x) (wF m₁ m₂ v' x)
    (xF m₁ m₂ v' x)
  rwa [wF, wF, add_sub_add_left_eq_sub] at h

theorem hasCompactSupport_distOf (X : ℝ) (v v' : Competitor) :
    HasCompactSupport (distOf m₁ m₂ X v v') := by
  refine HasCompactSupport.intro (isCompact_supports v v') fun x hx => ?_
  simp only [mem_union, not_or] at hx
  rw [distOf_eq, wF_eq hx.1.1 hx.2.1, xF_eq hx.1.2 hx.2.2, Horocyclic.dist_self]

theorem exists_lipschitzWith_distOf (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hX : 0 ≤ X) (v v' : Competitor) :
    ∃ c, LipschitzWith c (distOf m₁ m₂ X v v') :=
  exists_lipschitzWith (Horocyclic.locallyLipschitz_dist hX (locallyLipschitz_wF v)
    (locallyLipschitz_xF h₁ h₂ v) (locallyLipschitz_wF v') (locallyLipschitz_xF h₁ h₂ v'))
    (hasCompactSupport_distOf X v v')

/-- The midpoint of two competitors. -/
private def midC (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hX : 0 ≤ X) (v v' : Competitor) : Competitor where
  u x := Horocyclic.midW X (wF m₁ m₂ v x) (xF m₁ m₂ v x) (wF m₁ m₂ v' x) (xF m₁ m₂ v' x) -
    higgsW m₁ m₂ x
  η x := Horocyclic.midXi (wF m₁ m₂ v x) (xF m₁ m₂ v x) (wF m₁ m₂ v' x) (xF m₁ m₂ v' x) -
    refXi m₁ m₂ x
  supp_u := by
    refine HasCompactSupport.intro (isCompact_supports v v') fun x hx => ?_
    simp only [mem_union, not_or] at hx
    rw [← wF_eq hx.1.1 hx.2.1, ← xF_eq hx.1.2 hx.2.2, Horocyclic.midW_self, wF,
      image_eq_zero_of_notMem_tsupport hx.1.1, add_zero, sub_self]
  supp_η := by
    refine HasCompactSupport.intro (isCompact_supports v v') fun x hx => ?_
    simp only [mem_union, not_or] at hx
    rw [← wF_eq hx.1.1 hx.2.1, ← xF_eq hx.1.2 hx.2.2, Horocyclic.midXi_self, xF,
      image_eq_zero_of_notMem_tsupport hx.1.2, add_zero, sub_self]
  lip_u := by
    refine exists_lipschitzWith ?_ ?_
    · exact (((contDiff_fst.sub contDiff_snd : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 - p.2)
        ).locallyLipschitz.comp ((Horocyclic.locallyLipschitz_midW hX (locallyLipschitz_wF v)
          (locallyLipschitz_xF h₁ h₂ v) (locallyLipschitz_wF v')
          (locallyLipschitz_xF h₁ h₂ v')).prodMk contDiff_higgsW.locallyLipschitz) :)
    · refine HasCompactSupport.intro (isCompact_supports v v') fun x hx => ?_
      simp only [mem_union, not_or] at hx
      rw [← wF_eq hx.1.1 hx.2.1, ← xF_eq hx.1.2 hx.2.2, Horocyclic.midW_self, wF,
        image_eq_zero_of_notMem_tsupport hx.1.1, add_zero, sub_self]
  lip_η := by
    refine exists_lipschitzWith ?_ ?_
    · exact (((contDiff_fst.sub contDiff_snd : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 - p.2)
        ).locallyLipschitz.comp ((Horocyclic.locallyLipschitz_midXi (locallyLipschitz_wF v)
          (locallyLipschitz_xF h₁ h₂ v) (locallyLipschitz_wF v')
          (locallyLipschitz_xF h₁ h₂ v')).prodMk
          (exists_lipschitzWith_refXi (add_pos h₁ h₂).le).choose_spec.locallyLipschitz) :)
    · refine HasCompactSupport.intro (isCompact_supports v v') fun x hx => ?_
      simp only [mem_union, not_or] at hx
      rw [← wF_eq hx.1.1 hx.2.1, ← xF_eq hx.1.2 hx.2.2, Horocyclic.midXi_self, xF,
        image_eq_zero_of_notMem_tsupport hx.1.2, add_zero, sub_self]

private theorem wF_midC (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hX : 0 ≤ X) (v v' : Competitor) :
    wF m₁ m₂ (midC h₁ h₂ hX v v') = fun x =>
      Horocyclic.midW X (wF m₁ m₂ v x) (xF m₁ m₂ v x) (wF m₁ m₂ v' x) (xF m₁ m₂ v' x) :=
  funext fun _ => add_sub_cancel _ _

private theorem xF_midC (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hX : 0 ≤ X) (v v' : Competitor) :
    xF m₁ m₂ (midC h₁ h₂ hX v v') = fun x =>
      Horocyclic.midXi (wF m₁ m₂ v x) (xF m₁ m₂ v x) (wF m₁ m₂ v' x) (xF m₁ m₂ v' x) :=
  funext fun _ => add_sub_cancel _ _

private theorem distOf_midC (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hX : 0 ≤ X) (v v' : Competitor)
    (x : E3) : distOf m₁ m₂ X v (midC h₁ h₂ hX v v') x = distOf m₁ m₂ X v v' x / 2 := by
  rw [distOf_eq, wF_midC, xF_midC]
  exact Horocyclic.dist_mid hX _ _ _ _

/-- Convexity of the energy of competitors. -/
private theorem energy_midC (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hX : 0 < X) (v v' : Competitor) :
    energyU (midC h₁ h₂ hX.le v v') + X * energyXi m₁ m₂ (midC h₁ h₂ hX.le v v') ≤
      (energyU v + X * energyXi m₁ m₂ v) / 2 + (energyU v' + X * energyXi m₁ m₂ v') / 2 -
        (∫ x, ‖fderiv ℝ (distOf m₁ m₂ X v v') x‖ ^ 2) / 8 := by
  have i1 := integrable_norm_sq_fderiv (exists_lipschitzWith_distOf h₁ h₂ hX.le v v')
    (hasCompactSupport_distOf X v v')
  have i2 := integrable_density h₁ h₂ X v
  have i3 := integrable_density h₁ h₂ X v'
  have h3 : ∫ x, density m₁ m₂ X (midC h₁ h₂ hX.le v v') x ≤
      ∫ x, (density m₁ m₂ X v x / 2 + density m₁ m₂ X v' x / 2 -
        ‖fderiv ℝ (distOf m₁ m₂ X v v') x‖ ^ 2 / 4) := by
    refine integral_mono_ae (integrable_density h₁ h₂ X _)
      (((i2.div_const 2).add (i3.div_const 2)).sub (i1.div_const 4)) ?_
    filter_upwards [ae_differentiableAt (locallyLipschitz_wF (m₁ := m₁) (m₂ := m₂) v),
      ae_differentiableAt (locallyLipschitz_xF h₁ h₂ v),
      ae_differentiableAt (locallyLipschitz_wF (m₁ := m₁) (m₂ := m₂) v'),
      ae_differentiableAt (locallyLipschitz_xF h₁ h₂ v')] with x ha hs hb ht
    have h4 := Horocyclic.energy_mid_le hX ha hs hb ht
    have h5 : fderiv ℝ (distOf m₁ m₂ X v v') x = fderiv ℝ (fun y => Horocyclic.dist X
      (wF m₁ m₂ v y) (xF m₁ m₂ v y) (wF m₁ m₂ v' y) (xF m₁ m₂ v' y)) x := rfl
    simp only [density, wF_midC, xF_midC, h5]
    linarith
  have h4 : ∫ x, (density m₁ m₂ X v x / 2 + density m₁ m₂ X v' x / 2 -
      ‖fderiv ℝ (distOf m₁ m₂ X v v') x‖ ^ 2 / 4) = (∫ x, density m₁ m₂ X v x / 2) +
        (∫ x, density m₁ m₂ X v' x / 2) - ∫ x, ‖fderiv ℝ (distOf m₁ m₂ X v v') x‖ ^ 2 / 4 := by
    rw [← integral_add (i2.div_const 2) (i3.div_const 2)]
    exact integral_sub ((i2.div_const 2).add (i3.div_const 2)) (i1.div_const 4)
  rw [integral_density h₁ h₂, h4, integral_div, integral_div, integral_div,
    integral_density h₁ h₂, integral_density h₁ h₂] at h3
  linarith

/-- Repeated midpoints towards `v₀`. -/
private theorem exists_energy_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hX : 0 < X) (v₀ v : Competitor)
    (j : ℕ) : ∃ v' : Competitor,
      (∀ x, distOf m₁ m₂ X v₀ v' x = (1 / 2) ^ j * distOf m₁ m₂ X v₀ v x) ∧
      energyU v' + X * energyXi m₁ m₂ v' ≤
        (1 - (1 / 2) ^ j) * (energyU v₀ + X * energyXi m₁ m₂ v₀) +
          (1 / 2) ^ j * (energyU v + X * energyXi m₁ m₂ v) - (1 / 2) ^ j * (1 - (1 / 2) ^ j) *
            ((∫ x, ‖fderiv ℝ (distOf m₁ m₂ X v₀ v) x‖ ^ 2) / 2) := by
  induction j with
  | zero => exact ⟨v, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v', h3, h4⟩ := ih
    refine ⟨midC h₁ h₂ hX.le v₀ v', fun x => ?_, (energy_midC h₁ h₂ hX v₀ v').trans ?_⟩
    · rw [distOf_midC, h3, pow_succ]
      ring
    · have h5 : ∫ x, ‖fderiv ℝ (distOf m₁ m₂ X v₀ v') x‖ ^ 2 =
          ((1 / 2) ^ j) ^ 2 * ∫ x, ‖fderiv ℝ (distOf m₁ m₂ X v₀ v) x‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        have h6 : distOf m₁ m₂ X v₀ v' = (1 / 2 : ℝ) ^ j • distOf m₁ m₂ X v₀ v :=
          funext fun x => by rw [h3, Pi.smul_apply, smul_eq_mul]
        simp only
        rw [h6, fderiv_const_smul_field, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs]
      have h6 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j / 2 := by ring
      rw [h5, h6]
      linarith

theorem bddBelow_energy (hX : 0 ≤ X) :
    BddBelow (range fun v : Competitor => energyU v + X * energyXi m₁ m₂ v) :=
  ⟨0, by
    rintro _ ⟨v, rfl⟩
    exact add_nonneg (energyU_nonneg v) (mul_nonneg hX (energyXi_nonneg v))⟩

theorem harmonicK_le (hX : 0 ≤ X) (v : Competitor) :
    harmonicK m₁ m₂ X ≤ energyU v + X * energyXi m₁ m₂ v :=
  ciInf_le (bddBelow_energy hX) v

/-- A competitor that is almost the best one for `X` is almost a strict minimum: the energy grows at
least with the square of the distance. -/
theorem energy_ge_of_almost_min (h₁ : 0 < m₁) (h₂ : 0 < m₂) {X ε : ℝ} (hX : 0 < X)
    {v₀ : Competitor}
    (h₀ : energyU v₀ + X * energyXi m₁ m₂ v₀ ≤ harmonicK m₁ m₂ X + ε) {t : ℝ}
    (ht : ∃ j : ℕ, t = (1 / 2) ^ j) (v : Competitor) :
    energyU v₀ + X * energyXi m₁ m₂ v₀ - ε / t +
      (1 - t) * ((∫ x, ‖fderiv ℝ (distOf m₁ m₂ X v₀ v) x‖ ^ 2) / 2) ≤
        energyU v + X * energyXi m₁ m₂ v := by
  obtain ⟨j, rfl⟩ := ht
  obtain ⟨v', -, h3⟩ := exists_energy_le h₁ h₂ hX v₀ v j
  have h4 := harmonicK_le (m₁ := m₁) (m₂ := m₂) hX.le v'
  have ht : (0 : ℝ) < (1 / 2) ^ j := by positivity
  set t : ℝ := (1 / 2) ^ j
  have h5 : ε = t * (ε / t) := by field_simp
  rw [h5] at h₀
  refine le_of_mul_le_mul_left (a := t) ?_ ht
  linarith

end Mid

/-! ### The Dirichlet form -/

section Dirichlet

variable {φ ψ : E3 → ℝ}

private theorem exists_lipschitzWith_add_smul (h : ∃ c, LipschitzWith c φ)
    (h' : ∃ c, LipschitzWith c ψ) (a : ℝ) : ∃ c, LipschitzWith c (φ + a • ψ) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨_, hc.add ((lipschitzWith_smul a).comp hc')⟩

private theorem norm_sq_fderiv_add_ae (h : ∃ c, LipschitzWith c φ) (h' : ∃ c, LipschitzWith c ψ)
    (a : ℝ) : ∀ᵐ x, ‖fderiv ℝ (φ + a • ψ) x‖ ^ 2 = ‖fderiv ℝ φ x‖ ^ 2 +
      2 * a * inner ℝ (gradient φ x) (gradient ψ x) + a ^ 2 * ‖fderiv ℝ ψ x‖ ^ 2 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  filter_upwards [ae_differentiableAt hc.locallyLipschitz,
    ae_differentiableAt hc'.locallyLipschitz] with x h1 h2
  have h3 (f : E3 → ℝ) : ‖fderiv ℝ f x‖ = ‖gradient f x‖ :=
    ((toDual ℝ E3).symm.norm_map (fderiv ℝ f x)).symm
  have h4 : gradient (φ + a • ψ) x = gradient φ x + a • gradient ψ x := by
    simp only [gradient]
    rw [fderiv_add h1 (h2.const_smul a), fderiv_const_smul h2, map_add, map_smulₛₗ]
    rfl
  rw [h3, h3, h3, h4, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

private theorem integrable_inner_gradient (h : ∃ c, LipschitzWith c φ) (hc : HasCompactSupport φ)
    (h' : ∃ c, LipschitzWith c ψ) (hc' : HasCompactSupport ψ) :
    Integrable fun x => inner ℝ (gradient φ x) (gradient ψ x) := by
  have i1 := integrable_norm_sq_fderiv h hc
  have i2 := integrable_norm_sq_fderiv h' hc'
  have i3 := integrable_norm_sq_fderiv (exists_lipschitzWith_add_smul h h' 1)
    (hc.add hc'.smul_left)
  refine (((i3.sub i1).sub i2).div_const 2).congr ?_
  filter_upwards [norm_sq_fderiv_add_ae h h' 1] with x hx
  simp only [Pi.sub_apply, hx]
  ring

private theorem integral_norm_sq_add (h : ∃ c, LipschitzWith c φ) (hc : HasCompactSupport φ)
    (h' : ∃ c, LipschitzWith c ψ) (hc' : HasCompactSupport ψ) (a : ℝ) :
    ∫ x, ‖fderiv ℝ (φ + a • ψ) x‖ ^ 2 = (∫ x, ‖fderiv ℝ φ x‖ ^ 2) +
      2 * a * (∫ x, inner ℝ (gradient φ x) (gradient ψ x)) +
        a ^ 2 * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
  rw [integral_congr_ae (norm_sq_fderiv_add_ae h h' a), integral_add_three
    (integrable_norm_sq_fderiv h hc) ((integrable_inner_gradient h hc h' hc').const_mul _)
    ((integrable_norm_sq_fderiv h' hc').const_mul _), integral_const_mul, integral_const_mul]

/-- The norm of `∇φ` in `L²`. -/
def gradNorm (φ : E3 → ℝ) : ℝ := √(∫ x, ‖fderiv ℝ φ x‖ ^ 2)

theorem gradNorm_nonneg (φ : E3 → ℝ) : 0 ≤ gradNorm φ := sqrt_nonneg _

theorem gradNorm_sq (φ : E3 → ℝ) : gradNorm φ ^ 2 = ∫ x, ‖fderiv ℝ φ x‖ ^ 2 :=
  sq_sqrt (integral_nonneg fun _ => by positivity)

/-- The inequality of Cauchy and Schwarz for the Dirichlet form. -/
private theorem abs_integral_inner_le (h : ∃ c, LipschitzWith c φ) (hc : HasCompactSupport φ)
    (h' : ∃ c, LipschitzWith c ψ) (hc' : HasCompactSupport ψ) :
    |∫ x, inner ℝ (gradient φ x) (gradient ψ x)| ≤ gradNorm φ * gradNorm ψ := by
  set I := ∫ x, inner ℝ (gradient φ x) (gradient ψ x) with hI
  have h1 : discrim (gradNorm ψ ^ 2) (2 * I) (gradNorm φ ^ 2) ≤ 0 := by
    refine discrim_le_zero fun a => ?_
    have h2 := integral_norm_sq_add h hc h' hc' a
    have h3 : 0 ≤ ∫ x, ‖fderiv ℝ (φ + a • ψ) x‖ ^ 2 := integral_nonneg fun _ => by positivity
    rw [h2, ← gradNorm_sq, ← gradNorm_sq, ← hI] at h3
    linarith
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (gradNorm_nonneg _) (gradNorm_nonneg _))
  rw [discrim] at h1
  linarith

private theorem gradNorm_add_smul_le (h : ∃ c, LipschitzWith c φ) (hc : HasCompactSupport φ)
    (h' : ∃ c, LipschitzWith c ψ) (hc' : HasCompactSupport ψ) {a : ℝ} (ha : |a| = 1) :
    gradNorm (φ + a • ψ) ≤ gradNorm φ + gradNorm ψ := by
  refine le_of_sq_le_sq ?_ (add_nonneg (gradNorm_nonneg _) (gradNorm_nonneg _))
  rw [gradNorm_sq, integral_norm_sq_add h hc h' hc' a, ← gradNorm_sq, ← gradNorm_sq,
    ← sq_abs a, ha]
  have h1 := abs_integral_inner_le h hc h' hc'
  have h2 := le_abs_self (a * ∫ x, inner ℝ (gradient φ x) (gradient ψ x))
  rw [abs_mul, ha] at h2
  linarith

/-- An almost best `u₀` is almost subharmonic. -/
theorem inner_le_of_almost_min (h₁ : 0 < m₁) (h₂ : 0 < m₂) {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε)
    {v₀ : Competitor} (h₀ : energyU v₀ + X * energyXi m₁ m₂ v₀ ≤ harmonicK m₁ m₂ X + ε)
    {g : E3 → ℝ} (hg : ∃ c, LipschitzWith c g) (hgc : HasCompactSupport g) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, inner ℝ (gradient v₀.u x) (gradient g x) ≤
      √ε * (1 + (∫ x, ‖fderiv ℝ g x‖ ^ 2) / 2) := by
  have hs : 0 < √ε := sqrt_pos.2 hε
  have hs2 : √ε * √ε = ε := mul_self_sqrt hε.le
  -- the competitor `u₀ - √ε g`
  let v : Competitor :=
    { u := v₀.u + (-√ε) • g
      η := v₀.η
      lip_u := exists_lipschitzWith_add_smul v₀.lip_u hg _
      lip_η := v₀.lip_η
      supp_u := v₀.supp_u.add hgc.smul_left
      supp_η := v₀.supp_η }
  have h3 : energyXi m₁ m₂ v ≤ energyXi m₁ m₂ v₀ := by
    rw [energyXi, energyXi]
    refine div_le_div_of_nonneg_right (integral_mono (integrable_energyXi h₁ h₂ v)
      (integrable_energyXi h₁ h₂ v₀) fun x => ?_) zero_le_two
    have h4 : v.u x ≤ v₀.u x := by
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hg0 x]
    simp only
    gcongr
  have h4 := harmonicK_le (m₁ := m₁) (m₂ := m₂) hX.le v
  have h5 : energyU v = energyU v₀ - √ε * (∫ x, inner ℝ (gradient v₀.u x) (gradient g x)) +
      ε * (∫ x, ‖fderiv ℝ g x‖ ^ 2) / 2 := by
    have h6 := integral_norm_sq_add v₀.lip_u v₀.supp_u hg hgc (-√ε)
    rw [energyU, energyU, h6, neg_sq, sq_sqrt hε.le]
    ring
  have h6 := mul_le_mul_of_nonneg_left h3 hX.le
  refine le_of_mul_le_mul_left (a := √ε) ?_ hs
  rw [← mul_assoc, hs2]
  linarith

/-- The norm of `∇u` of a competitor near an almost minimiser cannot be much smaller: up to terms
with `√ε` it is at least the norm for the almost minimiser minus the norm of the gradient of the
distance. -/
theorem gradNorm_ge_of_almost_min (h₁ : 0 < m₁) (h₂ : 0 < m₂) {X ε : ℝ} (hX : 0 < X)
    (hε : 0 < ε) {v₀ : Competitor}
    (h₀ : energyU v₀ + X * energyXi m₁ m₂ v₀ ≤ harmonicK m₁ m₂ X + ε) (v : Competitor) :
    gradNorm v₀.u ^ 2 - gradNorm v₀.u * gradNorm (distOf m₁ m₂ X v₀ v) -
      √ε * (1 + (gradNorm v₀.u + gradNorm v.u + gradNorm (distOf m₁ m₂ X v₀ v)) ^ 2 / 2) ≤
        gradNorm v₀.u * gradNorm v.u := by
  have hρ := exists_lipschitzWith_distOf h₁ h₂ hX.le v₀ v
  have hρc := hasCompactSupport_distOf (m₁ := m₁) (m₂ := m₂) X v₀ v
  set ρ := distOf m₁ m₂ X v₀ v with hρdef
  -- the function `h = ρ - (u - u₀) ≥ 0`
  set d : E3 → ℝ := v₀.u + (-1 : ℝ) • v.u with hd
  have hdl : ∃ c, LipschitzWith c d := exists_lipschitzWith_add_smul v₀.lip_u v.lip_u _
  have hdc : HasCompactSupport d := v₀.supp_u.add v.supp_u.smul_left
  set g : E3 → ℝ := d + (1 : ℝ) • ρ with hg
  have hgl : ∃ c, LipschitzWith c g := exists_lipschitzWith_add_smul hdl hρ _
  have hgc : HasCompactSupport g := hdc.add hρc.smul_left
  have hg0 (x : E3) : 0 ≤ g x := by
    have h3 := (abs_le.1 (abs_sub_le_distOf (m₁ := m₁) (m₂ := m₂) hX.le v₀ v x)).1
    simp only [hg, hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have h3 := inner_le_of_almost_min h₁ h₂ hX hε h₀ hgl hgc hg0
  -- linearity of the Dirichlet form, by polarisation
  have h4 {φ₁ φ₂ : E3 → ℝ} (k₁ : ∃ c, LipschitzWith c φ₁) (k₂ : ∃ c, LipschitzWith c φ₂)
      (c₁ : HasCompactSupport φ₁) (c₂ : HasCompactSupport φ₂) (a : ℝ) :
      ∫ x, inner ℝ (gradient v₀.u x) (gradient (φ₁ + a • φ₂) x) =
        (∫ x, inner ℝ (gradient v₀.u x) (gradient φ₁ x)) +
          a * ∫ x, inner ℝ (gradient v₀.u x) (gradient φ₂ x) := by
    have j1 := integrable_inner_gradient v₀.lip_u v₀.supp_u k₁ c₁
    have j2 := integrable_inner_gradient v₀.lip_u v₀.supp_u k₂ c₂
    rw [← integral_const_mul, ← integral_add j1 (j2.const_mul a)]
    obtain ⟨b₁, l₁⟩ := k₁
    obtain ⟨b₂, l₂⟩ := k₂
    refine integral_congr_ae ?_
    filter_upwards [ae_differentiableAt l₁.locallyLipschitz,
      ae_differentiableAt l₂.locallyLipschitz] with x d1 d2
    have h5 : gradient (φ₁ + a • φ₂) x = gradient φ₁ x + a • gradient φ₂ x := by
      simp only [gradient]
      rw [fderiv_add d1 (d2.const_smul a), fderiv_const_smul d2, map_add, map_smulₛₗ]
      rfl
    simp only [h5, inner_add_right, inner_smul_right]
  have h5 : ∫ x, inner ℝ (gradient v₀.u x) (gradient v₀.u x) = gradNorm v₀.u ^ 2 := by
    rw [gradNorm_sq]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [real_inner_self_eq_norm_sq]
    congr 1
    exact (toDual ℝ E3).symm.norm_map (fderiv ℝ v₀.u x)
  rw [hg, h4 hdl hρ hdc hρc, hd, h4 v₀.lip_u v.lip_u v₀.supp_u v.supp_u, h5, ← hd, ← hg,
    ← gradNorm_sq] at h3
  have h6 := (abs_le.1 (abs_integral_inner_le v₀.lip_u v₀.supp_u v.lip_u v.supp_u)).2
  have h7 := (abs_le.1 (abs_integral_inner_le v₀.lip_u v₀.supp_u hρ hρc)).1
  have h8 : gradNorm g ≤ gradNorm v₀.u + gradNorm v.u + gradNorm ρ :=
    (gradNorm_add_smul_le hdl hdc hρ hρc abs_one).trans (by
      gcongr
      exact gradNorm_add_smul_le v₀.lip_u v₀.supp_u v.lip_u v.supp_u (by simp))
  have h9 : √ε * (1 + gradNorm g ^ 2 / 2) ≤
      √ε * (1 + (gradNorm v₀.u + gradNorm v.u + gradNorm ρ) ^ 2 / 2) := by
    have := gradNorm_nonneg g
    gcongr
  linarith

end Dirichlet

/-! ### A lower bound for small `X` -/

section LowerBound

/-- The flux `e^{2w₀} ∂_z refXi`, which does not depend on `z`. -/
private def flux (m₁ m₂ : ℝ) (x : E3) : ℝ :=
  √((m₁ + m₂) / π) * rexp (-(m₁ * x 0 ^ 2 + m₂ * x 1 ^ 2))

private theorem contDiff_flux : ContDiff ℝ 1 (flux m₁ m₂) := by
  unfold flux
  fun_prop

private theorem integral_flux {φ : E3 → ℝ} (h : ∃ c, LipschitzWith c φ)
    (hc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x (flux m₁ m₂ x • EuclideanSpace.single 2 1) = 0 := by
  refine (integral_fderiv_apply h hc (Y := fun x => flux m₁ m₂ x • EuclideanSpace.single 2 1)
    (contDiff_flux.smul contDiff_const)).trans ?_
  have h1 (x : E3) : LinearMap.trace ℝ E3
      (fderiv ℝ (fun y => flux m₁ m₂ y • (EuclideanSpace.single 2 1 : E3)) x) = 0 := by
    have h2 : HasFDerivAt (flux m₁ m₂) (√((m₁ + m₂) / π) • (rexp (-(m₁ * x 0 ^ 2 + m₂ * x 1 ^ 2)) •
        -(m₁ • (2 • x 0 ^ 1) • co 0 + m₂ • (2 • x 1 ^ 1) • co 1))) x :=
      (((((hasFDerivAt_co 0 x).pow 2).const_mul m₁).add
        (((hasFDerivAt_co 1 x).pow 2).const_mul m₂)).neg.exp).const_mul _
    rw [(h2.smul_const (EuclideanSpace.single 2 1 : E3)).fderiv, trace_smulRight_single]
    simp
  simp [h1]

private theorem integrable_gaussG_mul (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v : Competitor) :
    Integrable fun x => gaussG m₁ m₂ x * (2 - rexp (-2 * v.u x)) := by
  obtain ⟨c, hc⟩ := v.lip_u
  have h3 : Continuous fun x => 2 - rexp (-2 * v.u x) := by
    have := hc.continuous
    fun_prop
  obtain ⟨B, hB⟩ := v.supp_u.isCompact.exists_bound_of_continuousOn h3.continuousOn
  refine (integrable_gaussG h₁ h₂).mul_bdd (c := max B 1) h3.aestronglyMeasurable
    (.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport v.u
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    norm_num

/-- The lower bound for the second part of the energy by the dual problem. -/
private theorem integral_gaussG_mul_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v : Competitor) :
    ∫ x, gaussG m₁ m₂ x * (2 - rexp (-2 * v.u x)) ≤ 2 * energyXi m₁ m₂ v := by
  have hm := add_pos h₁ h₂
  have i1 := integrable_gaussG_mul h₁ h₂ v
  have i2 : Integrable fun x => fderiv ℝ v.η x (flux m₁ m₂ x • EuclideanSpace.single 2 1) :=
    integrable_fderiv_apply v.lip_η v.supp_η (contDiff_flux.continuous.smul continuous_const)
  have h3 : ∫ x, (gaussG m₁ m₂ x * (2 - rexp (-2 * v.u x)) +
      2 * fderiv ℝ v.η x (flux m₁ m₂ x • EuclideanSpace.single 2 1)) ≤ 2 * energyXi m₁ m₂ v := by
    rw [energyXi, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    obtain ⟨c, hc⟩ := v.lip_η
    refine integral_mono_ae (i1.add (i2.const_mul 2)) (integrable_energyXi h₁ h₂ v) ?_
    filter_upwards [ae_differentiableAt hc.locallyLipschitz] with x hx
    have h4 : fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x =
        (√((m₁ + m₂) / π) * rexp (-(m₁ + m₂) * x 2 ^ 2)) • co 2 + fderiv ℝ v.η x := by
      rw [← (hasFDerivAt_refXi x).fderiv]
      exact fderiv_fun_add (hasFDerivAt_refXi x).differentiableAt hx
    set D := fderiv ℝ (fun y => refXi m₁ m₂ y + v.η y) x
    -- the derivative in the direction of `z`
    set q := D (EuclideanSpace.single 2 1) with hq
    have h5 : q ^ 2 ≤ ‖D‖ ^ 2 := by
      have h6 := D.le_opNorm (EuclideanSpace.single 2 1)
      simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h6
      exact sq_le_sq' (abs_le.1 h6).1 (abs_le.1 h6).2
    have h6 : q = √((m₁ + m₂) / π) * rexp (-(m₁ + m₂) * x 2 ^ 2) +
        fderiv ℝ v.η x (EuclideanSpace.single 2 1) := by
      rw [hq, h4]
      simp
    set c₀ := √((m₁ + m₂) / π) with hc₀
    have h7 : c₀ ^ 2 = (m₁ + m₂) / π := sq_sqrt (by positivity)
    have h8 : gaussG m₁ m₂ x = flux m₁ m₂ x * (c₀ * rexp (-(m₁ + m₂) * x 2 ^ 2)) := by
      rw [gaussG, flux, ← hc₀, ← h7, mul_mul_mul_comm, ← exp_add, ← sq]
      congr 2
      ring
    have h9 : (rexp (-(higgsW m₁ m₂ x + v.u x)) * flux m₁ m₂ x) ^ 2 =
        gaussG m₁ m₂ x * rexp (-2 * v.u x) := by
      rw [gaussG, flux, ← hc₀, ← h7, mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul,
        mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
      congr 2
      rw [higgsW]
      push_cast
      ring
    have h10 : rexp (2 * (higgsW m₁ m₂ x + v.u x)) = rexp (higgsW m₁ m₂ x + v.u x) ^ 2 := by
      rw [← exp_natCast_mul]
      push_cast
      rfl
    have h11 : rexp (higgsW m₁ m₂ x + v.u x) * rexp (-(higgsW m₁ m₂ x + v.u x)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have h12 := sq_nonneg (rexp (higgsW m₁ m₂ x + v.u x) * q -
      rexp (-(higgsW m₁ m₂ x + v.u x)) * flux m₁ m₂ x)
    have h13 : rexp (2 * (higgsW m₁ m₂ x + v.u x)) * q ^ 2 ≤
        rexp (2 * (higgsW m₁ m₂ x + v.u x)) * ‖D‖ ^ 2 := by gcongr
    refine le_trans ?_ h13
    rw [map_smul, smul_eq_mul, h10]
    have h14 : flux m₁ m₂ x * q = gaussG m₁ m₂ x +
        flux m₁ m₂ x * fderiv ℝ v.η x (EuclideanSpace.single 2 1) := by rw [h6, h8]; ring
    have h15 : (rexp (higgsW m₁ m₂ x + v.u x) * q -
        rexp (-(higgsW m₁ m₂ x + v.u x)) * flux m₁ m₂ x) ^ 2 =
        rexp (higgsW m₁ m₂ x + v.u x) ^ 2 * q ^ 2 - 2 * (flux m₁ m₂ x * q) +
          (rexp (-(higgsW m₁ m₂ x + v.u x)) * flux m₁ m₂ x) ^ 2 := by
      linear_combination (-2 * q * flux m₁ m₂ x) * h11
    rw [h15, h9, h14] at h12
    linarith
  rw [integral_add i1 (i2.const_mul 2), integral_const_mul, integral_flux v.lip_η v.supp_η] at h3
  linarith

/-- The Gauss function is at most a multiple of the divergence of `x (1 + |x|²)^{-3/2}`. -/
private theorem exists_gaussG_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, gaussG m₁ m₂ x ≤ B * (1 + ‖x‖ ^ 2) ^ (-(5 / 2) : ℝ) := by
  set m := min m₁ m₂ with hm
  have hm0 : 0 < m := lt_min h₁ h₂
  have hm3 := add_pos h₁ h₂
  refine ⟨(m₁ + m₂) / π * (rexp m * (6 / m ^ 3)), by positivity, fun x => ?_⟩
  rw [gaussG, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set s := 1 + ‖x‖ ^ 2 with hs
  have hs1 : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  have hs0 : 0 < s := by linarith
  have h3 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have h4 : -(m₁ * x 0 ^ 2 + m₂ * x 1 ^ 2 + (m₁ + m₂) * x 2 ^ 2) ≤ m + -(m * s) := by
    have h5 : m ≤ m₁ := min_le_left _ _
    have h6 : m ≤ m₂ := min_le_right _ _
    rw [hs, h3]
    nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (x 0)),
      mul_le_mul_of_nonneg_right h6 (sq_nonneg (x 1)),
      mul_le_mul_of_nonneg_right (by linarith : m ≤ m₁ + m₂) (sq_nonneg (x 2))]
  have h5 : rexp (-(m * s)) ≤ 6 / m ^ 3 * s ^ (-(5 / 2) : ℝ) := by
    have h6 := pow_div_factorial_le_exp (m * s) (by positivity) 3
    have h7 : rexp (-(m * s)) ≤ 6 / (m * s) ^ 3 := by
      rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
      norm_num [Nat.factorial] at h6
      linarith
    have h8 : (s ^ 3)⁻¹ ≤ s ^ (-(5 / 2) : ℝ) := by
      rw [← rpow_natCast, ← rpow_neg hs0.le]
      exact rpow_le_rpow_of_exponent_le hs1 (by norm_num)
    calc rexp (-(m * s)) ≤ 6 / (m * s) ^ 3 := h7
      _ = 6 / m ^ 3 * (s ^ 3)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ rexp (m + -(m * s)) := exp_le_exp.2 h4
    _ = rexp m * rexp (-(m * s)) := exp_add _ _
    _ ≤ rexp m * (6 / m ^ 3 * s ^ (-(5 / 2) : ℝ)) := by gcongr
    _ = _ := by ring

/-- An inequality of the type of Hardy: the integral of `φ ≥ 0` against the Gauss function is
bounded by the norm of `∇φ`. -/
private theorem exists_integral_gaussG_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : E3 → ℝ, (∃ c, LipschitzWith c φ) → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → ∀ X : ℝ, 0 ≤ X →
        X * ∫ x, gaussG m₁ m₂ x * φ x ≤ (∫ x, ‖fderiv ℝ φ x‖ ^ 2) / 2 + C * X ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_gaussG_le h₁ h₂
  -- the vector field `Y = x (1 + |x|²)^{-3/2}`
  set Y : E3 → E3 := fun x => (1 + ‖x‖ ^ 2) ^ (-(3 / 2) : ℝ) • x with hYdef
  have hpos (x : E3) : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hY : ContDiff ℝ 1 Y :=
    (ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_norm_sq ℝ))
      fun x => (hpos x).ne').smul contDiff_id
  have hdiv (x : E3) : LinearMap.trace ℝ E3 (fderiv ℝ Y x) =
      3 * (1 + ‖x‖ ^ 2) ^ (-(5 / 2) : ℝ) := by
    have h3 : HasFDerivAt (fun y : E3 => 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
    have h4 := (Real.hasDerivAt_rpow_const (p := -(3 / 2))
      (.inl (hpos x).ne')).comp_hasFDerivAt x h3
    have h5 := h4.smul (hasFDerivAt_id x)
    have h6 : fderiv ℝ Y x = _ := h5.fderiv
    rw [h6]
    push_cast
    rw [map_add, map_smul, trace_smulRight_single]
    have h7 : (1 + ‖x‖ ^ 2) ^ (-(3 / 2) : ℝ) = (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(5 / 2) : ℝ) := by
      nth_rewrite 2 [← rpow_one (1 + ‖x‖ ^ 2)]
      rw [← rpow_add (hpos x)]
      norm_num
    have h8 : LinearMap.trace ℝ E3 LinearMap.id = 3 := by
      rw [LinearMap.trace_id]
      simp
    rw [h8]
    simp only [Function.comp_apply, _root_.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul, nsmul_eq_mul, id_eq]
    rw [h7]
    have h9 : (-(3 / 2) - 1 : ℝ) = -(5 / 2) := by norm_num
    rw [h9]
    push_cast
    ring
  have hYn (x : E3) : ‖Y x‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ (-4 / 2 : ℝ) := by
    rw [hYdef]
    simp only
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), ← rpow_natCast, ← rpow_mul
      (hpos x).le]
    have h3 : (1 + ‖x‖ ^ 2) ^ (-4 / 2 : ℝ) =
        (1 + ‖x‖ ^ 2) ^ (-(3 / 2) * ((2 : ℕ) : ℝ) : ℝ) * (1 + ‖x‖ ^ 2) := by
      nth_rewrite 3 [← rpow_one (1 + ‖x‖ ^ 2)]
      rw [← rpow_add (hpos x)]
      norm_num
    rw [h3]
    gcongr
    linarith
  have hYi : Integrable fun x : E3 => (1 + ‖x‖ ^ 2) ^ (-4 / 2 : ℝ) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  refine ⟨(∫ x : E3, (1 + ‖x‖ ^ 2) ^ (-4 / 2 : ℝ)) * B ^ 2 / 2,
    by positivity, fun φ hφ hφc hφ0 X hX => ?_⟩
  have i1 := integrable_norm_sq_fderiv hφ hφc
  have i2 := integrable_fderiv_apply hφ hφc hY.continuous
  have hφ' : Continuous φ := hφ.choose_spec.continuous
  have h3 : ∫ x, gaussG m₁ m₂ x * φ x ≤ B * ∫ x, φ x * LinearMap.trace ℝ E3 (fderiv ℝ Y x) := by
    rw [← integral_const_mul]
    have h4 : Continuous fun x : E3 => LinearMap.trace ℝ E3 (fderiv ℝ Y x) := by
      simp only [hdiv]
      exact continuous_const.mul (Continuous.rpow_const (by fun_prop) fun x => .inl (hpos x).ne')
    have h5 : Continuous (gaussG m₁ m₂) := by
      unfold gaussG
      fun_prop
    refine integral_mono ((h5.mul hφ').integrable_of_hasCompactSupport hφc.mul_left)
      (((hφ'.mul h4).integrable_of_hasCompactSupport hφc.mul_right).const_mul B) fun x => ?_
    simp only
    rw [hdiv]
    have h6 := mul_le_mul_of_nonneg_right (hB x) (hφ0 x)
    have h7 : 0 ≤ B * (1 + ‖x‖ ^ 2) ^ (-(5 / 2) : ℝ) * φ x :=
      mul_nonneg (by positivity) (hφ0 x)
    linarith
  have h4 : ∫ x, φ x * LinearMap.trace ℝ E3 (fderiv ℝ Y x) = -∫ x, fderiv ℝ φ x (Y x) := by
    rw [integral_fderiv_apply hφ hφc hY, neg_neg]
  have h5 : ∫ x, -(X * B) * fderiv ℝ φ x (Y x) ≤
      ∫ x, (‖fderiv ℝ φ x‖ ^ 2 / 2 + X ^ 2 * B ^ 2 / 2 * (1 + ‖x‖ ^ 2) ^ (-4 / 2 : ℝ)) := by
    refine integral_mono (i2.const_mul _) ((i1.div_const 2).add (hYi.const_mul _)) fun x => ?_
    simp only
    have h6 := (fderiv ℝ φ x).le_opNorm (Y x)
    rw [Real.norm_eq_abs] at h6
    have h7 : X ^ 2 * B ^ 2 / 2 * ‖Y x‖ ^ 2 ≤
        X ^ 2 * B ^ 2 / 2 * (1 + ‖x‖ ^ 2) ^ (-4 / 2 : ℝ) := by gcongr; exact hYn x
    have h8 : -(X * B) * fderiv ℝ φ x (Y x) ≤ X * B * (‖fderiv ℝ φ x‖ * ‖Y x‖) := by
      have h9 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h6) (mul_nonneg hX hB0)
      linarith
    nlinarith [sq_nonneg (‖fderiv ℝ φ x‖ - X * B * ‖Y x‖)]
  rw [integral_const_mul, integral_add (i1.div_const 2) (hYi.const_mul _), integral_div,
    integral_const_mul] at h5
  rw [h4] at h3
  have h6 := mul_le_mul_of_nonneg_left h3 hX
  linarith

/-- **The lower bound of second order**: `K(X) ≥ K_X(0) X - C X²` with one constant `C` for all
`X`. -/
theorem exists_le_harmonicK (h₁ : 0 < m₁) (h₂ : 0 < m₂) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X →
    slopeZero m₁ m₂ * X - C * X ^ 2 ≤ harmonicK m₁ m₂ X := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_gaussG_le h₁ h₂
  refine ⟨C, hC0, fun X hX => ?_⟩
  let r : Competitor :=
    { u := 0, η := 0, lip_u := ⟨0, .const 0⟩, lip_η := ⟨0, .const 0⟩
      supp_u := .zero, supp_η := .zero }
  have hr : energyU r + X * energyXi m₁ m₂ r = X * slopeZero m₁ m₂ := by
    rw [energyXi_ref h₁ h₂ r rfl rfl, energyU]
    simp [r]
  have : Nonempty Competitor := ⟨r⟩
  refine le_ciInf fun v => ?_
  have hρ := exists_lipschitzWith_distOf h₁ h₂ hX.le r v
  have hρc := hasCompactSupport_distOf (m₁ := m₁) (m₂ := m₂) X r v
  have hρ0 := distOf_nonneg (m₁ := m₁) (m₂ := m₂) hX.le r v
  have h3 := hC _ hρ hρc hρ0 X hX.le
  set ρ := distOf m₁ m₂ X r v with hρdef
  have hρ' : Continuous ρ := hρ.choose_spec.continuous
  obtain ⟨R, hR⟩ := hρc.exists_bound_of_continuous hρ'
  have iG := integrable_gaussG h₁ h₂
  have hG0 (x : E3) : 0 ≤ gaussG m₁ m₂ x := by
    have := add_pos h₁ h₂
    unfold gaussG
    positivity
  have iρ : Integrable fun x => gaussG m₁ m₂ x * ρ x :=
    iG.mul_bdd hρ'.aestronglyMeasurable (.of_forall hR)
  set I := ∫ x, gaussG m₁ m₂ x * ρ x
  set P := ∫ x, ‖fderiv ℝ ρ x‖ ^ 2 with hP
  -- the inequality at the points `t = 2^{-j}` of the segment from the reference map to `v`
  have h4 (j : ℕ) : X * slopeZero m₁ m₂ - X * rexp (2 * (1 / 2) ^ j * R) * I +
      (1 - (1 / 2) ^ j) * (P / 2) ≤ energyU v + X * energyXi m₁ m₂ v := by
    obtain ⟨v', g1, g2⟩ := exists_energy_le h₁ h₂ hX r v j
    have ht : (0 : ℝ) < (1 / 2) ^ j := by positivity
    rw [← hρdef] at g1
    rw [← hρdef, ← hP, hr] at g2
    set t : ℝ := (1 / 2) ^ j
    have g3 : ∫ x, (gaussG m₁ m₂ x - 2 * t * rexp (2 * t * R) * (gaussG m₁ m₂ x * ρ x)) ≤
        2 * energyXi m₁ m₂ v' := by
      refine (integral_mono (iG.sub (iρ.const_mul _)) (integrable_gaussG_mul h₁ h₂ v')
        fun x => ?_).trans (integral_gaussG_mul_le h₁ h₂ v')
      have k1 := abs_sub_le_distOf (m₁ := m₁) (m₂ := m₂) hX.le r v' x
      rw [g1, ← abs_neg, neg_sub] at k1
      have k2 : -v'.u x ≤ t * ρ x := by
        have k3 := (abs_le.1 k1).1
        simp only [r, Pi.zero_apply, sub_zero] at k3
        linarith
      have k3 : rexp (-2 * v'.u x) ≤ rexp (2 * (t * ρ x)) := exp_le_exp.2 (by linarith)
      have k4 : rexp (2 * (t * ρ x)) ≤ 1 + 2 * (t * ρ x) * rexp (2 * (t * ρ x)) := by
        have k5 := add_one_le_exp (-(2 * (t * ρ x)))
        have k6 : rexp (-(2 * (t * ρ x))) * rexp (2 * (t * ρ x)) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        nlinarith [exp_pos (2 * (t * ρ x))]
      have k5 : rexp (2 * (t * ρ x)) ≤ rexp (2 * t * R) := by
        have k6 : ρ x ≤ R := (le_abs_self _).trans (hR x)
        rw [mul_assoc]
        gcongr
      have k6 : 2 * (t * ρ x) * rexp (2 * (t * ρ x)) ≤ 2 * (t * ρ x) * rexp (2 * t * R) := by
        have := hρ0 x
        gcongr
      have k7 := mul_le_mul_of_nonneg_left
        (by linarith : 1 - 2 * (t * ρ x) * rexp (2 * t * R) ≤ 2 - rexp (-2 * v'.u x)) (hG0 x)
      simp only [Pi.sub_apply]
      linarith
    rw [integral_sub iG (iρ.const_mul _), integral_const_mul, integral_gaussG h₁ h₂] at g3
    have g4 := energyU_nonneg v'
    have g5 := mul_le_mul_of_nonneg_left g3 hX.le
    refine le_of_mul_le_mul_left (a := t) ?_ ht
    linarith
  have h5 : Tendsto (fun j : ℕ => X * slopeZero m₁ m₂ - X * rexp (2 * (1 / 2) ^ j * R) * I +
      (1 - (1 / 2) ^ j) * (P / 2)) atTop
      (𝓝 (X * slopeZero m₁ m₂ - X * rexp (2 * 0 * R) * I + (1 - 0) * (P / 2))) := by
    have h6 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine (tendsto_const_nhds.sub ((tendsto_const_nhds.mul ?_).mul_const I)).add
      ((tendsto_const_nhds.sub h6).mul_const _)
    exact (continuous_exp.tendsto _).comp ((h6.const_mul 2).mul_const R)
  have h6 := le_of_tendsto' h5 h4
  rw [mul_zero, zero_mul, exp_zero, mul_one, sub_zero, one_mul] at h6
  linarith

end LowerBound

end Proton
