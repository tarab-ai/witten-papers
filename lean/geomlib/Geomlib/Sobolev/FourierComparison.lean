/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sobolev.MemH1
import Mathlib.Analysis.Distribution.Sobolev

/-!
# Comparison with the Sobolev spaces of Mathlib

Mathlib defines the Sobolev space `H^{s, p}` by the Fourier transform: a tempered distribution `f`
belongs to it if `(1 - (2 π)⁻² Δ) ^ (s / 2) f` is a function in `L^p`
(`TemperedDistribution.MemSobolev`). We show that for `s = 1` and `p = 2` this is the space of the
functions in `L²` with a weak derivative in `L²` (`MemH1`).

This file is separate, so that the other files do not import the Fourier transform.

## Main statements

* `TemperedDistribution.memSobolev_add_one_iff`: `f` is in `H^{s + 1}` if and only if `f` and its
  partial derivatives are in `H^s`.
* `memH1_iff_lineDerivOp`: the weak derivative of a function in `L²` is its derivative as a
  tempered distribution.
* `exists_memH1_iff_memSobolev`, `TemperedDistribution.memSobolev_one_iff_exists_memH1`: **the two
  definitions of the Sobolev space agree.**
* `MemH1.memSobolev_norm`: an application: `‖u‖` is in `H¹` if `u` is. In the definition by the
  Fourier transform this is not visible.
* `exists_memSobolev_one_not_schwartzMap`: an example, the function `max (1 - |x|) 0` on the line.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Section 4.1.
-/

open MeasureTheory Set Filter TemperedDistribution
open scoped Topology ContDiff ENNReal SchwartzMap LineDeriv Laplacian Real

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [Fintype ι]
  (b : OrthonormalBasis ι ℝ E)

/-! ### The scale of Sobolev spaces -/

namespace TemperedDistribution

/-- The Bessel potential of order two is the operator `1 - (2 π)⁻² Δ`. -/
theorem besselPotential_two [NormedSpace ℂ F] (f : 𝓢'(E, F)) :
    besselPotential E F 2 f = f - ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ) • Δ f := by
  have h1 : (fun x : E => (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
      (fun _ => 1) + fun x => ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    simp
  have h2 : (fun x : E => ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have h3 : besselPotential E F 2 f =
      f + fourierMultiplierCLM F (fun x => ((‖x‖ ^ 2 : ℝ) : ℂ)) f := by
    rw [besselPotential, h1, fourierMultiplierCLM_apply, smulLeftCLM_add (by fun_prop) h2]
    simp [fourierMultiplierCLM_apply, FourierTransform.fourierInv_add]
  rw [h3, laplacian_eq_fourierMultiplierCLM, sub_eq_add_neg]
  congr 1
  have h4 : ((2 * π) ^ 2)⁻¹ * -(2 * π) ^ 2 = -1 := by
    field_simp
  rw [Complex.coe_smul, smul_smul, h4, neg_one_smul, neg_neg]

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A tempered distribution belongs to `H^{s + 1}` if and only if it and its partial derivatives
belong to `H^s`. -/
theorem memSobolev_add_one_iff {s : ℝ} {f : 𝓢'(E, F)} :
    MemSobolev (s + 1) 2 f ↔ MemSobolev s 2 f ∧ ∀ i, MemSobolev s 2 (∂_{b i} f) := by
  refine ⟨fun h => ⟨h.mono (by linarith), fun i => by simpa using h.lineDerivOp (m := b i)⟩,
    fun ⟨h, hd⟩ => ?_⟩
  have h1 : MemSobolev (s - 1) 2 (besselPotential E F 2 f) := by
    have h2 : MemSobolev (s - 1) 2 (Δ f) := by
      rw [laplacian_eq_sum b f]
      have h3 (t : Finset ι) : MemSobolev (s - 1) 2 (∑ i ∈ t, ∂_{b i} (∂_{b i} f)) := by
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert i t hi ih =>
          rw [Finset.sum_insert hi]
          exact (hd i).lineDerivOp.add ih
      exact h3 _
    rw [besselPotential_two]
    exact (h.mono (by linarith)).sub (h2.smul _)
  rw [memSobolev_besselPotential_iff] at h1
  convert! h1 using 1
  ring

end TemperedDistribution

/-! ### Weak derivatives and derivatives of tempered distributions -/

section weak

variable [NormedSpace ℂ F] [CompleteSpace F] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Schwartz functions belong to `H¹`. -/
theorem SchwartzMap.memH1 (g : 𝓢(E, F)) : MemH1 g (fderiv ℝ g) μ :=
  ⟨HasWeakFDeriv.of_contDiff (g.smooth 1), g.memLp 2 two_ne_zero μ,
    (SchwartzMap.fderivCLM ℝ E F g).memLp 2 two_ne_zero μ⟩

/-- A function `u'` in `L²` is the weak derivative of the function `u` in `L²` if and only if the
derivative of the tempered distribution `u` in every direction `w` is given by the function
`x ↦ u' x w`. -/
theorem memH1_iff_lineDerivOp (u : Lp F 2 μ) {u' : E → E →L[ℝ] F} (hu' : MemLp u' 2 μ) :
    MemH1 u u' μ ↔ ∀ w : E, ∂_{w} (u : 𝓢'(E, F)) =
      (((hu'.clm_apply_const w).toLp (fun x => u' x w) : Lp F 2 μ) : 𝓢'(E, F)) := by
  have hl (w : E) (g : 𝓢(E, ℂ)) :
      (∂_{w} (u : 𝓢'(E, F))) g = -∫ x, fderiv ℝ g x w • u x ∂μ := by
    rw [lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => neg_smul _ _)
  have hr (w : E) (g : 𝓢(E, ℂ)) :
      (((hu'.clm_apply_const w).toLp (fun x => u' x w) : Lp F 2 μ) : 𝓢'(E, F)) g =
        ∫ x, g x • u' x w ∂μ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [(hu'.clm_apply_const w).coeFn_toLp] with x hx
    rw [hx]
  constructor
  · intro h w
    ext g
    rw [hl, hr, neg_eq_iff_eq_neg]
    exact h.integral_bilin_deriv (ContinuousLinearMap.lsmul ℝ ℂ).flip (SchwartzMap.memH1 g) w
  · intro h
    have hu := Lp.memLp u
    refine ⟨hasWeakFDeriv_iff_apply.2 ⟨isOpen_univ, ?_, ?_, fun φ hφ w => ?_⟩, hu, hu'⟩
    · exact locallyIntegrableOn_univ.2 (hu.locallyIntegrable one_le_two)
    · exact locallyIntegrableOn_univ.2 (hu'.locallyIntegrable one_le_two)
    · have h1 : ContDiff ℝ ∞ fun x => (φ x : ℂ) := Complex.ofRealCLM.contDiff.comp hφ.contDiff
      have h2 : HasCompactSupport fun x => (φ x : ℂ) :=
        hφ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
      have h3 (x : E) : fderiv ℝ (fun x => (φ x : ℂ)) x w = ((fderiv ℝ φ x w : ℝ) : ℂ) := by
        have h5 : HasFDerivAt (fun x => (φ x : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ φ x) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x
            (hφ.contDiff.differentiable (by simp) x).hasFDerivAt
        rw [h5.fderiv]
        rfl
      have h4 := congrArg (fun T : 𝓢'(E, F) => T (h2.toSchwartzMap h1)) (h w)
      beta_reduce at h4
      rw [hl, hr] at h4
      refine Eq.trans ?_ (h4.symm.trans (congrArg _ ?_))
      · exact integral_congr_ae (Eventually.of_forall fun x => (Complex.coe_smul _ _).symm)
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (congrArg (fun z : ℂ => z • u x) (h3 x)).trans (Complex.coe_smul _ _)

end weak

/-! ### The comparison -/

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The two definitions of the Sobolev space `H¹` agree**: a function in `L²` has a weak
derivative in `L²` if and only if it is in the space `H^{1, 2}` defined by the Fourier transform. -/
theorem exists_memH1_iff_memSobolev (u : Lp F 2 (volume : Measure E)) :
    (∃ u', MemH1 u u' volume) ↔ MemSobolev 1 2 (u : 𝓢'(E, F)) := by
  set b := stdOrthonormalBasis ℝ E
  have h0 : MemSobolev 0 2 (u : 𝓢'(E, F)) := memSobolev_zero_iff.2 ⟨u, rfl⟩
  have h1 := memSobolev_add_one_iff b (s := 0) (f := (u : 𝓢'(E, F)))
  rw [zero_add] at h1
  rw [h1]
  constructor
  · rintro ⟨u', h⟩
    exact ⟨h0, fun i => memSobolev_zero_iff.2
      ⟨_, (memH1_iff_lineDerivOp u h.memLp_deriv).1 h (b i)⟩⟩
  · rintro ⟨-, h⟩
    choose v hv using fun i => memSobolev_zero_iff.1 (h i)
    have hm : MemLp (fun x => ∑ i, (innerSL ℝ (b i)).smulRight (v i x)) 2 volume :=
      memLp_finsetSum _ fun i _ =>
        (StrongDual.smulRightL ℝ E F (innerSL ℝ (b i))).comp_memLp' (Lp.memLp (v i))
    refine ⟨_, (memH1_iff_lineDerivOp u hm).2 fun w => ?_⟩
    have h2 : (hm.clm_apply_const w).toLp _ = ∑ i, ((inner ℝ (b i) w : ℝ) : ℂ) • v i := by
      refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => ((inner ℝ (b i) w : ℝ) : ℂ) • v i,
        ae_all_iff.2 fun i => Lp.coeFn_smul ((inner ℝ (b i) w : ℝ) : ℂ) (v i)] with x h3 h4
      rw [h3, Finset.sum_apply, _root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h4]
      exact (Complex.coe_smul _ _).symm
    have h3 : ∂_{w} (u : 𝓢'(E, F)) = ∑ i, ((inner ℝ (b i) w : ℝ) : ℂ) • ∂_{b i} (u : 𝓢'(E, F)) := by
      conv_lhs => rw [← b.sum_repr w]
      rw [LineDeriv.lineDerivOp_left_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LineDeriv.lineDerivOp_left_smul, b.repr_apply_apply]
      exact (Complex.coe_smul _ _).symm
    rw [h2, h3, ← Lp.toTemperedDistributionCLM_apply (∑ i, _), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Lp.toTemperedDistributionCLM_apply, hv]

/-- The tempered distributions in `H^{1, 2}` are the functions in `L²` with a weak derivative in
`L²`. -/
theorem TemperedDistribution.memSobolev_one_iff_exists_memH1 {f : 𝓢'(E, F)} :
    MemSobolev 1 2 f ↔ ∃ (u : Lp F 2 (volume : Measure E)) (u' : E → E →L[ℝ] F),
      MemH1 u u' volume ∧ f = u := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := memSobolev_zero_iff.1 (h.mono zero_le_one)
    obtain ⟨u', hu⟩ := (exists_memH1_iff_memSobolev u).2 h
    exact ⟨u, u', hu, rfl⟩
  · rintro ⟨u, u', hu, rfl⟩
    exact (exists_memH1_iff_memSobolev u).1 ⟨u', hu⟩

/-- If a function is in `H¹`, then its norm is in the space `H^{1, 2}` defined by the Fourier
transform. -/
theorem MemH1.memSobolev_norm {u : E → F} {u' : E → E →L[ℝ] F} (h : MemH1 u u' volume) :
    MemSobolev 1 2 (((h.memLp.norm.ofReal (K := ℂ)).toLp fun x => ((‖u x‖ : ℝ) : ℂ) :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  let _ := InnerProductSpace.rclikeToReal ℂ F
  have h1 := h.norm.clm_comp Complex.ofRealCLM
  exact (exists_memH1_iff_memSobolev _).1 ⟨_, h1.congr_ae (MemLp.coeFn_toLp _).symm
    (Eventually.of_forall fun _ => rfl)⟩

/-! ### Examples -/

/-- `|g|` is in `H^{1, 2}` for every Schwartz function `g`, although it is not differentiable at a
simple zero of `g`. -/
example (g : 𝓢(E, F)) :
    MemSobolev 1 2 ((((SchwartzMap.memH1 g).memLp.norm.ofReal (K := ℂ)).toLp
      fun x => ((‖g x‖ : ℝ) : ℂ) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) :=
  (SchwartzMap.memH1 g).memSobolev_norm

/-- A Lipschitz function with compact support is in `H¹`. Its derivative exists almost everywhere by
Rademacher's theorem. -/
theorem LipschitzWith.memH1 {u : E → ℝ} {C : NNReal} (hu : LipschitzWith C u)
    (hc : HasCompactSupport u) {μ : Measure E} [μ.IsAddHaarMeasure] :
    MemH1 u (fderiv ℝ u) μ :=
  ⟨.of_locallyLipschitzOn isOpen_univ hu.locallyLipschitz.locallyLipschitzOn,
    hu.continuous.memLp_of_hasCompactSupport hc,
    (hc.fderiv ℝ).memLp_of_bound (measurable_fderiv ℝ u).aestronglyMeasurable C
      (.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hu)⟩

/-- The function `max (1 - |x|) 0` on the line is in `H^{1, 2}`, and it is not almost everywhere
equal to a Schwartz function. -/
theorem exists_memSobolev_one_not_schwartzMap : ∃ u : Lp ℂ 2 (volume : Measure ℝ),
    u =ᵐ[volume] (fun x => ((max (1 - |x|) 0 : ℝ) : ℂ)) ∧ MemSobolev 1 2 (u : 𝓢'(ℝ, ℂ)) ∧
      ¬∃ g : 𝓢(ℝ, ℂ), u =ᵐ[volume] g := by
  have h1 : LipschitzWith 1 fun x : ℝ => max (1 - |x|) 0 := by
    have h := (LipschitzWith.const (1 : ℝ)).sub (lipschitzWith_one_norm (E := ℝ))
    rw [zero_add] at h
    exact h.max_const 0
  have h2 : HasCompactSupport fun x : ℝ => max (1 - |x|) 0 := by
    refine .intro (isCompact_Icc (a := -1) (b := 1)) fun x hx => max_eq_right ?_
    rw [mem_Icc, ← abs_le, not_le] at hx
    linarith
  have h3 := (h1.memH1 h2 (μ := volume)).clm_comp Complex.ofRealCLM
  refine ⟨h3.memLp.toLp _, h3.memLp.coeFn_toLp, memSobolev_one_iff_exists_memH1.2
    ⟨_, _, h3.congr_ae h3.memLp.coeFn_toLp.symm .rfl, rfl⟩, fun ⟨g, hg⟩ => ?_⟩
  have h4 : (fun x : ℝ => ((max (1 - |x|) 0 : ℝ) : ℂ)) = g :=
    (Complex.continuous_ofReal.comp h1.continuous).ae_eq_iff_eq volume g.continuous |>.1
      (h3.memLp.coeFn_toLp.symm.trans hg)
  -- near the origin `|x| = 1 - re (g x)`, which is differentiable
  refine not_differentiableAt_abs_zero (DifferentiableAt.congr_of_eventuallyEq
    (f := fun x => 1 - (g x).re) ?_ ?_)
  · exact (differentiableAt_const _).sub
      (Complex.reCLM.differentiableAt.comp 0 g.differentiableAt)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
    rw [← h4]
    simp [max_eq_left (sub_nonneg.2 hx.le)]
