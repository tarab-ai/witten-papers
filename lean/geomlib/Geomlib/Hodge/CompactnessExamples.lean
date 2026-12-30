/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Examples
import Geomlib.Hodge.LocalCompactness
import Geomlib.Hodge.LossOfDomain
import Geomlib.Manifold.Complete.Core
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Examples for the theorems on compactness and on bounded primitives

* The line with the measure `exp (-x²) dx`. This manifold is not compact, and the function `1` is
  harmonic. The inequality `R² ∫_{|x| > R} u² ≤ ‖u‖² + ‖u'‖²` (`HodgeExamples.sq_mul_tail_le`) gives
  uniform tails; so the domain of `d` on functions is compactly embedded in `L²`, the space of
  harmonic functions has finite dimension and the range of `d` is closed.
* The circle: the Green operator is compact, and it is diagonal in a basis of eigenforms.
* The angular form on the punctured plane is not cohomologous to a form with compact support.
* Contractions of the punctured plane: the space `N 1` is not zero, since the angular form is not
  exact on an annulus. The interval `(0, 1)`: all forms `f dx` have primitives with bounds.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal
open FormExamples LpForm MetricExamples

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

/-! ### The line with a Gaussian measure -/

/-- The density `exp (-x²)`. -/
noncomputable def gaussDensity (x : ℝ) : ℝ≥0 := ⟨Real.exp (-x ^ 2), (Real.exp_pos _).le⟩

/-- The measure `exp (-x²) dx` on the line. -/
noncomputable def gaussVolume : Measure ℝ := volume.withDensity fun x => gaussDensity x

theorem continuous_gaussDensity : Continuous gaussDensity :=
  continuous_induced_rng.2 (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2))

theorem isLocallyHaarOn_gaussVolume : IsLocallyHaarOn 𝓘(ℝ, ℝ) univ gaussVolume :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).withDensity continuous_gaussDensity.continuousOn
    fun _ _ => Real.exp_pos _

instance : IsLocallyFiniteMeasure gaussVolume :=
  IsLocallyFiniteMeasure.withDensity_coe continuous_gaussDensity

theorem integral_gaussVolume (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussVolume = ∫ x, Real.exp (-x ^ 2) * f x :=
  integral_withDensity_eq_integral_smul continuous_gaussDensity.measurable f

/-- The inequality `∫ x² φ² ≤ ∫ φ² + ∫ φ'²` for the measure `exp (-x²) dx`. -/
theorem integral_sq_mul_sq_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, x ^ 2 * φ x ^ 2 ∂gaussVolume ≤
      ∫ x, φ x ^ 2 ∂gaussVolume + ∫ x, deriv φ x ^ 2 ∂gaussVolume := by
  have hd := hφ.continuous_deriv le_rfl
  have hφc := hφ.continuous
  have h1 : Integrable (fun x => φ x ^ 2) gaussVolume :=
    (by fun_prop : Continuous fun x => φ x ^ 2).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have h2 : Integrable (fun x => deriv φ x ^ 2) gaussVolume :=
    (by fun_prop : Continuous fun x => deriv φ x ^ 2).integrable_of_hasCompactSupport
      (hc.deriv.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have h3 : Integrable (fun x => x ^ 2 * φ x ^ 2) gaussVolume :=
    (by fun_prop : Continuous fun x => x ^ 2 * φ x ^ 2).integrable_of_hasCompactSupport
      ((hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_left)
  -- the integral of a derivative
  set ψ : ℝ → ℝ := fun x => x * φ x ^ 2 * Real.exp (-x ^ 2)
  have hψ : ContDiff ℝ 1 ψ := by fun_prop
  have hψc : HasCompactSupport ψ :=
    ((hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_left).mul_right
  have h4 (x : ℝ) : deriv ψ x = Real.exp (-x ^ 2) *
      (φ x ^ 2 + 2 * x * φ x * deriv φ x - 2 * (x ^ 2 * φ x ^ 2)) := by
    have h5 := (hφ.differentiable one_ne_zero x).hasDerivAt
    have h6 : HasDerivAt ψ ((1 * φ x ^ 2 + x * (2 * φ x ^ 1 * deriv φ x)) * Real.exp (-x ^ 2) +
        x * φ x ^ 2 * (Real.exp (-x ^ 2) * -(2 * x ^ 1 * 1))) x := by
      refine ((hasDerivAt_id x).mul (h5.pow 2)).mul ?_
      exact ((hasDerivAt_id x).pow 2).neg.exp
    rw [h6.deriv]
    ring
  have h5 : 0 ≤ ∫ x, (φ x ^ 2 + deriv φ x ^ 2 - x ^ 2 * φ x ^ 2) ∂gaussVolume := by
    rw [← integral_deriv_eq_zero hψ hψc, integral_gaussVolume]
    refine integral_mono ((hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hψc.deriv)
      ((integrable_withDensity_iff_integrable_smul continuous_gaussDensity.measurable).1
        ((h1.add h2).sub h3)) fun x => ?_
    dsimp only
    rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    nlinarith [sq_nonneg (x * φ x - deriv φ x)]
  have h6 : ∫ x, (φ x ^ 2 + deriv φ x ^ 2 - x ^ 2 * φ x ^ 2) ∂gaussVolume = _ :=
    integral_sub (h1.add h2) h3
  have h7 : ∫ x, (φ x ^ 2 + deriv φ x ^ 2) ∂gaussVolume = _ := integral_add h1 h2
  rw [h6, h7] at h5
  linarith

/-- The restriction of a form to the complement of `[-R, R]`. -/
noncomputable def tail (R : ℝ) : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume →L[ℝ]
    LpForm 𝓘(ℝ, ℝ) ℝ 0 2 (gaussVolume.restrict (closedBall 0 R)ᶜ) :=
  ofMeasureLE ℝ Measure.restrict_le_self

/-- The inequality for a pair in the closure of a subspace. -/
private theorem le_of_mem_closure {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : Submodule ℝ (X × Y)} {A : X →L[ℝ] Z} {R : ℝ}
    (h : ∀ u v, (u, v) ∈ G → R ^ 2 * ‖A u‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2) {u : X} {v : Y}
    (huv : (u, v) ∈ G.topologicalClosure) : R ^ 2 * ‖A u‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h1 : IsClosed {z : X × Y | R ^ 2 * ‖A z.1‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (s := (G : Set (X × Y))) (fun z hz => h z.1 z.2 hz) h1 huv

private theorem norm_sq_of_ae_eq_const {ν : Measure ℝ} {u : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 ν} {φ : ℝ → ℝ}
    (h : ∀ᵐ x ∂ν, u x = const ℝ (φ x)) : ‖u‖ ^ 2 = ∫ x, φ x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  have h1 (x : ℝ) : formInner ℝ (V := TangentSpace 𝓘(ℝ, ℝ) x) (const ℝ (φ x)) (const ℝ (φ x)) =
      φ x ^ 2 :=
    (formInner_tangentSpace (fun y => const ℝ (φ y)) (fun y => const ℝ (φ y)) x).trans
      ((formInner_const _ _).trans (sq _).symm)
  exact integral_congr_ae (h.mono fun x hx => (congrArg₂ (formInner ℝ) hx hx).trans (h1 x))

private theorem norm_sq_of_ae_eq_smul_dt {ν : Measure ℝ} {v : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 ν} {φ : ℝ → ℝ}
    (h : ∀ᵐ x ∂ν, v x = φ x • dt) : ‖v‖ ^ 2 = ∫ x, φ x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  have h1 (x : ℝ) : formInner ℝ (V := TangentSpace 𝓘(ℝ, ℝ) x) (φ x • dt) (φ x • dt) = φ x ^ 2 :=
    (formInner_tangentSpace (fun y => φ y • dt) (fun y => φ y • dt) x).trans
      ((formInner_smul_dt _ _).trans (sq _).symm)
  exact integral_congr_ae (h.mono fun x hx => (congrArg₂ (formInner ℝ) hx hx).trans (h1 x))

private theorem tail_aux {R : ℝ} (hR : 0 ≤ R) (u : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume)
    (v : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 gaussVolume)
    (h : (u, v) ∈ testGraph 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume univ ℝ) :
    R ^ 2 * ‖tail R u‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  obtain ⟨α, hα, hu, hv⟩ := h
  obtain ⟨φ, hφ, hφc, -, h2, h3⟩ := exists_eq_const_of_isTestForm hα
  have hle : gaussVolume.restrict (closedBall 0 R)ᶜ ≤ gaussVolume := Measure.restrict_le_self
  have h4 := norm_sq_of_ae_eq_const (hu.mono fun x hx => hx.trans (h2 x))
  have h5 := norm_sq_of_ae_eq_smul_dt (hv.mono fun x hx => hx.trans (h3 x))
  have h6 := norm_sq_of_ae_eq_const (u := tail R u) (φ := φ) (by
    filter_upwards [coeFn_ofMeasureLE ℝ hle u, ae_restrict_of_ae hu] with x hx hx'
    exact hx.trans (hx'.trans (h2 x)))
  rw [h4, h5, h6, ← integral_const_mul]
  refine le_trans ?_ (integral_sq_mul_sq_le (hφ.of_le (by simp)) hφc)
  have hφ' := hφ.continuous
  have hi : Integrable (fun x => x ^ 2 * φ x ^ 2) gaussVolume :=
    (by fun_prop : Continuous fun x => x ^ 2 * φ x ^ 2).integrable_of_hasCompactSupport
      ((hφc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_left)
  have hi' : Integrable (fun x => R ^ 2 * φ x ^ 2) gaussVolume :=
    (by fun_prop : Continuous fun x => R ^ 2 * φ x ^ 2).integrable_of_hasCompactSupport
      ((hφc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_left)
  refine le_trans (setIntegral_mono_on hi'.integrableOn hi.integrableOn
    measurableSet_closedBall.compl fun x hx => ?_) (setIntegral_le_integral hi
      (Eventually.of_forall fun x => by positivity))
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at hx
  exact sq_le_sq' (by linarith [neg_abs_le x, abs_nonneg x]) hx.le |>.trans_eq (sq_abs x)

/-- **The inequality for the tails**: `R² ∫_{|x| > R} u² ≤ ‖u‖² + ‖u'‖²`. -/
theorem sq_mul_tail_le {R : ℝ} (hR : 0 ≤ R) {u : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume}
    {v : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 gaussVolume}
    (h : (u, v) ∈ (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume univ ℝ).graph) :
    R ^ 2 * ‖tail R u‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h1 := extDerivMin_eq_extDeriv (I := 𝓘(ℝ, ℝ)) (F := ℝ) (n := 0) (p := 2) (𝕜 := ℝ)
    isLocallyHaarOn_gaussVolume (by simp)
  have h2 := graph_extDerivMin (I := 𝓘(ℝ, ℝ)) (F := ℝ) (n := 0) (p := 2) (𝕜 := ℝ)
    isLocallyHaarOn_gaussVolume
  rw [h1] at h2
  exact le_of_mem_closure (tail_aux hR) (h2.le h)

private theorem ofReal_norm_tail (R : ℝ) (u : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume) :
    ENNReal.ofReal ‖tail R u‖ =
      eLpNorm (fun x => formNorm (u x)) 2 (gaussVolume.restrict (closedBall 0 R)ᶜ) := by
  have hle : gaussVolume.restrict (closedBall 0 R)ᶜ ≤ gaussVolume := Measure.restrict_le_self
  rw [norm_def, ENNReal.ofReal_toReal (tail R u).memLpForm.memLp_formNorm.eLpNorm_lt_top.ne]
  exact eLpNorm_congr_ae ((coeFn_ofMeasureLE ℝ hle u).mono fun x hx => congrArg formNorm hx)

/-- The tails of the elements of a ball for the norm of the graph are uniformly small. -/
theorem exists_isCompact_tail_le (C : ℝ) {ε : ℝ≥0} (hε : 0 < ε) : ∃ K : Set ℝ, IsCompact K ∧
    ∀ u v, (u, v) ∈ (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume univ ℝ).graph → ‖u‖ ≤ C → ‖v‖ ≤ C →
      eLpNorm (fun x => formNorm (u x)) 2 (gaussVolume.restrict Kᶜ) ≤ ε := by
  have hε' : (0 : ℝ) < ε := hε
  have hR : 0 < 2 * |C| / ε + 1 := by positivity
  refine ⟨closedBall 0 (2 * |C| / ε + 1), isCompact_closedBall _ _, fun u v h hu hv => ?_⟩
  rw [← ofReal_norm_tail, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
  have h1 := sq_mul_tail_le hR.le h
  have h2 : 2 * |C| ≤ (2 * |C| / ε + 1) * ε := by
    rw [add_mul, div_mul_cancel₀ _ hε'.ne', one_mul]
    linarith
  have h3 : ‖u‖ ^ 2 ≤ |C| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu.trans (le_abs_self C)) 2
  have h4 : ‖v‖ ^ 2 ≤ |C| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv.trans (le_abs_self C)) 2
  have h5 : (2 * |C|) ^ 2 ≤ ((2 * |C| / ε + 1) * ε) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  refine le_of_mul_le_mul_left ((sq_le_sq₀ (by positivity) (by positivity)).1 ?_) hR
  rw [mul_pow, mul_pow]
  rw [mul_pow, mul_pow] at h5
  linarith [sq_nonneg |C|]

/-- **On the line with the measure `exp (-x²) dx` the domain of `d` on functions is compactly
embedded in `L²`**, although the line is not compact. -/
theorem hasCompactEmbedding_gaussVolume :
    (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume univ ℝ).HasCompactEmbedding := by
  refine LinearPMap.hasCompactEmbedding_iff_seq.2 fun u C h1 h2 => ?_
  have hu (j : ℕ) := (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume univ ℝ).mem_graph (u j)
  refine exists_subseq_tendsto_of_tight_zero ℝ isLocallyHaarOn_gaussVolume h1
    (fun j => (mem_graph_extDeriv_iff (𝕜 := ℝ) isLocallyHaarOn_gaussVolume).1 (hu j))
    (locBoundedFormOn h2 univ) fun ε hε => ?_
  obtain ⟨K, hK, h⟩ := exists_isCompact_tail_le C hε
  exact ⟨K, hK, fun j => h _ _ (hu j) (h1 j) (h2 j)⟩

/-- The harmonic functions have uniform tails, so that they form a space of finite dimension. -/
example : FiniteDimensional ℝ (harmonic 𝓘(ℝ, ℝ) ℝ gaussVolume univ ℝ 0) :=
  finiteDimensional_of_tight isLocallyHaarOn_gaussVolume le_rfl fun ε hε => by
    obtain ⟨K, hK, h⟩ := exists_isCompact_tail_le 1 hε
    refine ⟨K, hK, fun u hu hu1 => h u 0 ?_ hu1 (norm_zero.trans_le zero_le_one)⟩
    exact LinearPMap.mem_ker_iff_mem_graph.1 hu

instance : IsFiniteMeasure gaussVolume := by
  have h1 : gaussVolume = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-x ^ 2)) := by
    refine congrArg _ (funext fun x => ?_)
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
    rfl
  rw [h1]
  refine isFiniteMeasure_withDensity_ofReal ?_
  simpa using (integrable_exp_neg_mul_sq one_pos).hasFiniteIntegral

/-- The function `1` is harmonic, so that the kernel of `d` is not zero. -/
example : harmonic 𝓘(ℝ, ℝ) ℝ gaussVolume univ ℝ 0 ≠ ⊥ := by
  have hμ := isLocallyHaarOn_gaussVolume
  have h1 : MemLpForm 𝓘(ℝ, ℝ) (mzeroForm 𝓘(ℝ, ℝ) fun _ : ℝ => (1 : ℝ)) 2 gaussVolume :=
    memLpForm_mzeroForm_iff.2 (memLp_const 1)
  have h2 := toLp_mem_graph_extDeriv (𝕜 := ℝ) hμ (MHasWeakExtDeriv.const isOpen_univ (1 : ℝ)) h1
    MemLpForm.zero
  refine (Submodule.ne_bot_iff _).2 ⟨h1.toLp, LinearPMap.mem_ker_iff_mem_graph.2 h2, fun h => ?_⟩
  have h3 := norm_sq_of_ae_eq_const (φ := fun _ => 1) (coeFn_toLp h1)
  rw [h, norm_zero, integral_gaussVolume] at h3
  simp only [one_pow, mul_one] at h3
  have h4 := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h4
  rw [h4] at h3
  nlinarith [Real.sqrt_pos.2 Real.pi_pos]

/-- **The inequality `‖u‖ ≤ 2 (‖u'‖ + ‖u‖_{[-2, 2]})`** for the measure `exp (-x²) dx`. -/
theorem norm_le_gaussVolume {u : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume}
    {v : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 gaussVolume}
    (h : (u, v) ∈ (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume univ ℝ).graph) : ‖u‖ ≤ 2 * (‖v‖ +
      (eLpNorm (fun x => formNorm (u x)) 2 (gaussVolume.restrict (closedBall 0 2))).toReal) := by
  have h1 := sq_mul_tail_le zero_le_two h
  have h2 := norm_le_restrict_add u (measurableSet_closedBall (x := (0 : ℝ)) (ε := 2))
  rw [← ofReal_norm_tail, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
  have h3 : 2 * ‖tail 2 u‖ ≤ ‖u‖ + ‖v‖ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    nlinarith [norm_nonneg u, norm_nonneg v]
  linarith [norm_nonneg v]

/-- **The Fredholm criterion** with the compact set `[-2, 2]`: the range of `d` on functions is
closed in `L²(exp (-x²) dx)`. -/
theorem isClosed_range_gaussVolume :
    IsClosed (range (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume univ ℝ)) :=
  (finiteDimensional_harmonic_and_isClosed_range_zero (𝕜 := ℝ) isLocallyHaarOn_gaussVolume
    (isCompact_closedBall (0 : ℝ) 2) (C := 2) fun _ _ h => norm_le_gaussVolume h).2

/-! ### The circle -/

/-- The Green operator of the circle is compact on functions and on 1-forms. -/
example (n : ℕ) : IsCompactOperator (green (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) ℝ
    isLocallyHaarOn_riemannianVolume n) := isCompactOperator_green _ n

/-- The 1-forms on the circle have an orthonormal basis of eigenforms of the Hodge Laplacian. -/
theorem exists_hilbertBasis_circle : ∃ (ι : Type)
    (b : HilbertBasis ι ℝ (LpForm (𝓡 1) ℝ 1 2 (riemannianVolume (𝓡 1) Circle)))
    (l : ι → ℝ), (∀ i, 0 ≤ l i) ∧
      (∀ i, (b i, l i • b i) ∈ (LinearPMap.hodgeLaplacian
        (extDeriv (𝓡 1) ℝ 0 2 (riemannianVolume (𝓡 1) Circle) univ ℝ)
        (extDeriv (𝓡 1) ℝ 1 2 (riemannianVolume (𝓡 1) Circle) univ ℝ)).graph) ∧
          Tendsto l cofinite atTop :=
  exists_hilbertBasis_hodgeLaplacian isLocallyHaarOn_riemannianVolume 0

/-- **The Green operator of the circle is diagonal** in a basis of eigenforms: `G b = l⁻¹ b` for the
eigenvalue `l ≠ 0`, and `G b = 0` for the harmonic forms `b`. -/
example : ∃ (ι : Type) (b : HilbertBasis ι ℝ (LpForm (𝓡 1) ℝ 1 2 (riemannianVolume (𝓡 1) Circle)))
    (l : ι → ℝ), Tendsto l cofinite atTop ∧ ∀ i, green (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) ℝ
      isLocallyHaarOn_riemannianVolume 1 (b i) = (l i)⁻¹ • b i := by
  obtain ⟨ι, b, l, -, h1, h2⟩ := exists_hilbertBasis_circle
  refine ⟨ι, b, l, h2, fun i => ?_⟩
  rcases eq_or_ne (l i) 0 with h | h
  · have h3 := h1 i
    rw [h, zero_smul, ← LinearPMap.mem_ker_iff_mem_graph,
      ker_hodgeLaplacian isLocallyHaarOn_riemannianVolume] at h3
    rw [h, inv_zero, zero_smul]
    exact green_eq_zero _ h3
  · exact green_eq_inv_smul_of_mem_graph_hodgeLaplacian _ h (h1 i)

/-- On the circle `⟪Gu, u⟫ = ‖δGu‖²` for the 1-forms `u`, since there are no 2-forms. -/
example (u : LpForm (𝓡 1) ℝ 1 2 (riemannianVolume (𝓡 1) Circle)) :
    ∃ v, (green (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) ℝ isLocallyHaarOn_riemannianVolume 1 u, v) ∈
        (codiff (𝓡 1) ℝ 0 (riemannianVolume (𝓡 1) Circle) univ ℝ).graph ∧
      inner ℝ (green (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) ℝ
        isLocallyHaarOn_riemannianVolume 1 u) u = ‖v‖ ^ 2 := by
  obtain ⟨-, -, v, w, -, -, h1, h2, -⟩ :=
    exists_eq_harmonic_add_green (𝕜 := ℝ) isLocallyHaarOn_riemannianVolume u
  have h3 : w = 0 := eq_zero_of_finrank_lt (by simp) w
  refine ⟨v, h1, (inner_green _ h1 h2).trans ?_⟩
  simp [h3]

/-! ### Bounded primitives with loss of domain -/

/-- An open annulus. -/
def openAnnulus (a b : ℝ) : Set ℂ := {z | ‖z‖ ∈ Ioo a b}

theorem isOpen_openAnnulus (a b : ℝ) : IsOpen (openAnnulus a b) :=
  isOpen_Ioo.preimage continuous_norm

theorem closure_openAnnulus_subset (a b : ℝ) : closure (openAnnulus a b) ⊆ {z | ‖z‖ ∈ Icc a b} :=
  closure_minimal (fun _ hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage continuous_norm)

theorem isCompact_closure_openAnnulus (a b : ℝ) : IsCompact (closure (openAnnulus a b)) :=
  (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset isClosed_closure fun _ hz =>
    mem_closedBall_zero_iff.2 (closure_openAnnulus_subset a b hz).2

/-- The angular form is not exact on any annulus around 0. -/
theorem not_exact_angularForm_openAnnulus {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ¬ ∃ v, LocMemLpFormOn 𝓘(ℝ, ℂ) v 2 volume (openAnnulus a b) ∧
      MHasWeakExtDeriv 𝓘(ℝ, ℂ) (openAnnulus a b) v angularForm := by
  have h1 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  refine not_exact_angularForm_of_radialAnnulus_subset (isOpen_openAnnulus a b) (fun z hz h => ?_)
    (c := (a ^ 2 + b ^ 2) / 2) (by nlinarith [sq_nonneg a])
    ⟨(b ^ 2 - a ^ 2) / 8, (b ^ 2 - a ^ 2) / 4, by linarith, by linarith⟩ fun z hz => ?_
  · have h2 := hz.1
    rw [show z = 0 from h, norm_zero] at h2
    exact h2.not_ge ha
  · obtain ⟨h2, h3⟩ := abs_le.1 (show |‖z‖ ^ 2 - (a ^ 2 + b ^ 2) / 2| ≤ (b ^ 2 - a ^ 2) / 4 from hz)
    exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg z) (by linarith),
      lt_of_pow_lt_pow_left₀ 2 (ha.trans hab.le) (by linarith)⟩

/-- The angular form is a closed form locally in `L²` on the punctured plane. -/
theorem angularForm_mem_locClosed :
    angularForm ∈ locClosed 𝓘(ℝ, ℂ) ℝ 1 volume ℝ (isOpen_compl_singleton (x := (0 : ℂ))) :=
  ⟨((contMDiffFormOn_iff_contDiffOn isOpen_compl_singleton (by simp)).2
    (contDiffOn_angularForm.of_le (by simp))).locMemLpFormOn isOpen_compl_singleton 2,
      weak_angularForm⟩

/-- **The class of the angular form contains no form with compact support in the punctured plane**:
otherwise it would be exact near 0, by the exactness of the sequence at infinity. -/
example : ¬ ∃ v₀ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ,
    v₀ ∈ locClosed 𝓘(ℝ, ℂ) ℝ 1 volume ℝ (isOpen_compl_singleton (x := (0 : ℂ))) ∧
      (∃ K, IsCompact K ∧ K ⊆ ({0}ᶜ : Set ℂ) ∧ ∀ᵐ x, x ∈ {0}ᶜ \ K → v₀ x = 0) ∧
        angularForm - v₀ ∈
          locExact 𝓘(ℝ, ℂ) ℝ volume ℝ (isOpen_compl_singleton (x := (0 : ℂ))) 1 := by
  intro h
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ)
  obtain ⟨K, hK, hK0, h⟩ := (exists_mem_locExact_sdiff_iff hμ (subset_univ _)
    angularForm_mem_locClosed).2 h
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 fun h => hK0 h rfl
  have h2 : openAnnulus 0 r ⊆ {0}ᶜ \ K := fun z hz =>
    ⟨fun h => hz.1.ne' (norm_eq_zero.2 h), h1 (mem_ball_zero_iff.2 hz.2)⟩
  exact not_exact_angularForm_openAnnulus le_rfl hr
    (locExact_mono (isOpen_openAnnulus 0 r) h2 1 h).2

/-- The annuli `3/4 < |z| < 5/2` and `1/2 < |z| < 3` in the punctured plane satisfy the hypotheses
of the theorem on contractions. -/
theorem nonempty_contraction_openAnnulus : Nonempty (Contraction 𝓘(ℝ, ℂ) ℝ volume ℝ
    (openAnnulus (3 / 4) (5 / 2)) (openAnnulus (1 / 2) 3) {0}ᶜ (isOpen_openAnnulus _ _)
      isOpen_compl_singleton) := by
  refine nonempty_contraction (isLocallyHaarOn_univ_of_isAddHaar volume) (isOpen_openAnnulus _ _)
    _ _ (isCompact_closure_openAnnulus _ _) (fun z hz => ?_) (isCompact_closure_openAnnulus _ _)
      fun z hz h => ?_
  · have h := closure_openAnnulus_subset _ _ hz
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h1 := (closure_openAnnulus_subset _ _ hz).1
    rw [show z = 0 from h, norm_zero] at h1
    norm_num at h1

/-- **The operator of finite rank in the theorem on contractions cannot be omitted**: in every
contraction for these annuli the space `N 1` is not zero. -/
example (c : Contraction 𝓘(ℝ, ℂ) ℝ volume ℝ (openAnnulus (3 / 4) (5 / 2)) (openAnnulus (1 / 2) 3)
    {0}ᶜ (isOpen_openAnnulus _ _) isOpen_compl_singleton) : c.N 1 ≠ ⊥ := by
  intro h
  obtain ⟨x, hx, h2⟩ := c.exists_mem 1 angularForm angularForm_mem_locClosed
  rw [h, Submodule.mem_bot] at hx
  subst hx
  have h3 := mem_locExact_congr_ae (isLocallyHaarOn_univ_of_isAddHaar volume) (subset_univ _) h2
    (v := angularForm) ((coeFn_zero (I := 𝓘(ℝ, ℂ)) (F := ℝ) (n := 1) (p := 2)
      (μ := volume)).mono fun z hz _ =>
        (congrArg (angularForm z - ·) hz).trans (sub_zero (angularForm z)))
  exact not_exact_angularForm_openAnnulus (by norm_num) (by norm_num) h3.2

/-- Primitives with bounds: on the interval `(0, 1)` every form `f dx`, with `f` locally in `L²`,
has a primitive on `(1/4, 3/4)` whose norm is bounded by the norm of `f` on a compact subset `K'` of
`(0, 1)`. There is no such bound for the primitives on `(0, 1)` itself, since the norm on `K'` does
not see the values of `f` near the ends. -/
example : ∃ (K' : Set ℝ) (C : ℝ), IsCompact K' ∧ K' ⊆ Ioo 0 1 ∧
    ∀ u : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ, LocMemLpFormOn 𝓘(ℝ, ℝ) u 2 volume (Ioo 0 1) →
      ∃ v : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 volume, MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioo (1 / 4) (3 / 4)) v u ∧
        ‖v‖ ≤ C * (eLpNorm (fun x => formNorm (V := TangentSpace 𝓘(ℝ, ℝ) x) (u x)) 2
          (volume.restrict K')).toReal := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℝ)
  obtain ⟨K', C, hK', -, hK'O, h⟩ := exists_primitive_norm_le (F := ℝ) (𝕜 := ℝ) hμ
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4))
    (Icc_subset_Ioo (by norm_num) (by norm_num)) 0
  refine ⟨K', C, hK', hK'O, fun u hu => ?_⟩
  obtain ⟨v, -, hv, hvC⟩ := h u ⟨hu, exists_primitive_Ioo hu⟩
  rw [interior_Icc] at hv
  exact ⟨v, hv, hvC⟩

end HodgeExamples
