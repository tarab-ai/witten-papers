/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.VariableSymbol

/-!
# Ellipticity on an open set and ellipticity at every point

An operator `P u = a(x) (du) + b(x) u` with variable coefficients is called elliptic on an open set
`Ω` (`VariableFirstOrder.IsEllipticOn`) if near every point the gradient of a function with compact
support is controlled in `L²` by `P φ` and `φ`. By `VariableFirstOrder.isEllipticOn_of_ellipticAt`
this holds for continuous coefficients if the operators with constant symbol `a(x₀)` are elliptic
for all `x₀ ∈ Ω`. This file contains the converse. So for operators with continuous coefficients the
two notions agree.

For the proof the gradient bound is applied to the functions `φ ((x - x₀) / t)` with small `t > 0`.
The part of order zero and the variation of the symbol disappear in the limit `t → 0`.

* `VariableFirstOrder.HasGradientBound.ellipticAt`: a gradient bound near `x₀` implies that `P` is
  elliptic at `x₀`.
* `VariableFirstOrder.isEllipticOn_iff_ellipticAt`: the equivalence.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace VariableFirstOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {F F' : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  {P : VariableFirstOrder E F F'} {x₀ : E} {U Ω : Set E} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The factor by which the norm in `L²` changes under the map `y ↦ x₀ + t y`. -/
private noncomputable def scale (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) :
    ℝ≥0∞ := ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| ^ (1 / 2 : ℝ≥0∞).toReal

private theorem eLpNorm_comp_eq {G : Type*} [NormedAddCommGroup G] (T : E ≃ₜ E) {t : ℝ}
    (ht : 0 < t) (hT : ∀ y, T y = x₀ + t • y) (g : E → G) :
    eLpNorm (g ∘ T) 2 μ = scale E t * eLpNorm g 2 μ := by
  have hm : μ.map T = ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| • μ := by
    have h1 : (T : E → E) = (fun y => x₀ + y) ∘ fun y => t • y := funext hT
    rw [h1, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul t),
      Measure.map_addHaar_smul μ ht.ne', Measure.map_smul, map_add_left_eq_self]
    exact (measurable_const_add x₀).aemeasurable
  rw [← T.measurableEmbedding.eLpNorm_map_measure, hm,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne', smul_eq_mul, scale]

/-- The gradient bound for the function `φ ((x - x₀) / t)`, in the variable `y = (x - x₀) / t`. -/
private theorem eLpNorm_fderiv_le_of_scaling {C : ℝ≥0}
    (hC : ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      eLpNorm (fderiv ℝ φ) 2 μ ≤ C * (eLpNorm (P.apply φ) 2 μ + eLpNorm φ 2 μ))
    {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {t : ℝ} (ht : 0 < t)
    (htU : ∀ y ∈ tsupport φ, x₀ + t • y ∈ U) :
    eLpNorm (fderiv ℝ φ) 2 μ ≤ C * (eLpNorm (fun y => P.symbol (x₀ + t • y) (fderiv ℝ φ y) +
      t • P.potential (x₀ + t • y) (φ y)) 2 μ + ‖t‖ₑ * eLpNorm φ 2 μ) := by
  let T : E ≃ₜ E := (Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft x₀)
  have hT (y : E) : T y = x₀ + t • y := rfl
  have hT' (x : E) : T.symm x = t⁻¹ • (-x₀ + x) := rfl
  let ψ : E → F := φ ∘ T.symm
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp ((contDiff_const.add contDiff_id).const_smul t⁻¹)
  have hψT : ψ ∘ T = φ := funext fun y => congrArg φ (T.symm_apply_apply y)
  have hψd (y : E) : fderiv ℝ ψ (T y) = t⁻¹ • fderiv ℝ φ y := by
    have h1 : HasFDerivAt T.symm (t⁻¹ • ContinuousLinearMap.id ℝ E) (T y) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (T y)).const_add (-x₀)).const_smul t⁻¹
    have h2 : HasFDerivAt φ (fderiv ℝ φ y) (T.symm (T y)) := by
      rw [T.symm_apply_apply]
      exact (hφ.differentiable (by simp) y).hasFDerivAt
    rw [(h2.comp (T y) h1).fderiv]
    ext v
    simp
  have h1 := hC ψ hψ (hφc.comp_homeomorph T.symm) fun x hx => by
    have h2 : x ∈ T.symm ⁻¹' tsupport φ := (tsupport_comp_eq_preimage φ T.symm).le hx
    have h3 := htU _ h2
    rwa [← hT, T.apply_symm_apply] at h3
  have ht' : ‖t‖ₑ * ‖t⁻¹‖ₑ = 1 := by
    rw [← eNorm_mul, mul_inv_cancel₀ ht.ne', eNorm_one]
  have h2 : (t • fun y => P.apply ψ (T y)) = fun y => P.symbol (x₀ + t • y) (fderiv ℝ φ y) +
      t • P.potential (x₀ + t • y) (φ y) := by
    funext y
    change t • (P.symbol (T y) (fderiv ℝ ψ (T y)) + P.potential (T y) (ψ (T y))) = _
    rw [hψd, map_smul, smul_add, smul_inv_smul₀ ht.ne', show ψ (T y) = φ y from congrFun hψT y, hT]
  calc eLpNorm (fderiv ℝ φ) 2 μ = ‖t‖ₑ * eLpNorm (fderiv ℝ ψ ∘ T) 2 μ := by
        rw [show fderiv ℝ ψ ∘ T = t⁻¹ • fderiv ℝ φ from funext hψd, eLpNorm_const_smul,
          ← mul_assoc, ht', one_mul]
    _ ≤ ‖t‖ₑ * (scale E t * (C * (eLpNorm (P.apply ψ) 2 μ + eLpNorm ψ 2 μ))) := by
        rw [eLpNorm_comp_eq T ht hT]
        gcongr
    _ = C * (‖t‖ₑ * (scale E t * eLpNorm (P.apply ψ) 2 μ) +
          ‖t‖ₑ * (scale E t * eLpNorm ψ 2 μ)) := by ring
    _ = _ := by
        rw [← eLpNorm_comp_eq T ht hT, ← eLpNorm_comp_eq T ht hT, hψT, ← eLpNorm_const_smul]
        congr 4

/-- **A gradient bound near `x₀` implies ellipticity at `x₀`**, for coefficients which are
continuous near `x₀`. -/
theorem HasGradientBound.ellipticAt (h : P.HasGradientBound U μ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hS : ContinuousOn P.symbol U) (hb : ContinuousOn P.potential U) : P.EllipticAt x₀ μ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun φ hφ hφc => ?_⟩
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  set N := eLpNorm (fderiv ℝ φ) 2 μ
  set b := eLpNorm φ 2 μ
  set a := eLpNorm (fun y => (P.frozen x₀).symbol (fderiv ℝ φ y)) 2 μ
  set M : ℝ≥0 := ‖P.potential x₀‖₊ + 1
  have hN : N ≠ ⊤ := (hφ'.memLp_of_hasCompactSupport (hφc.fderiv ℝ)).eLpNorm_ne_top
  have hb' : b ≠ ⊤ := (hφ.continuous.memLp_of_hasCompactSupport hφc).eLpNorm_ne_top
  have key (δ : ℝ≥0) (hδ : 0 < δ) : N ≤ C * (a + δ * (N + (M + 1) * b)) := by
    have h1 : ∀ᶠ x in 𝓝 x₀, ‖P.symbol x - P.symbol x₀‖ < δ := by
      have := ((hS.continuousAt (hU.mem_nhds hx₀)).sub_const (P.symbol x₀)).norm
      exact this.eventually_lt continuousAt_const (by simpa using hδ)
    have h2 : ∀ᶠ x in 𝓝 x₀, ‖P.potential x‖ < ‖P.potential x₀‖ + 1 :=
      (hb.continuousAt (hU.mem_nhds hx₀)).norm.eventually_lt continuousAt_const (lt_add_one _)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and (hU.mem_nhds hx₀))
    obtain ⟨R, hR0, hR⟩ := hφc.isCompact.isBounded.subset_closedBall_lt 0 0
    let t : ℝ := min δ (r / (2 * R))
    have ht : 0 < t := lt_min hδ (by positivity)
    let V : Set E := (fun y => x₀ + t • y) ⁻¹' ball x₀ r
    have hTc : Continuous fun y : E => x₀ + t • y := by fun_prop
    have hV : IsOpen V := isOpen_ball.preimage hTc
    have hφV : tsupport φ ⊆ V := fun y hy => by
      have h3 : ‖y‖ ≤ R := by simpa using hR hy
      have h4 : t * R ≤ r / 2 := by
        calc t * R ≤ r / (2 * R) * R := by gcongr; exact min_le_right _ _
          _ = r / 2 := by field_simp
      rw [mem_preimage, mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le]
      nlinarith [mul_le_mul_of_nonneg_left h3 ht.le]
    have h3 := eLpNorm_fderiv_le_of_scaling (x₀ := x₀) hC hφ hφc ht
      fun y hy => (hball _ (hφV hy)).2
    have e1 : eLpNorm (fun y => (P.symbol (x₀ + t • y) - P.symbol x₀) (fderiv ℝ φ y)) 2 μ ≤
        δ * N :=
      eLpNorm_clm_apply_le hV hφ' ((tsupport_fderiv_subset ℝ).trans hφV)
        ((hS.comp hTc.continuousOn fun y (hy : y ∈ V) => (hball _ hy).2).sub continuousOn_const)
          fun y hy => (hball _ hy).1.1.le
    have e2 : eLpNorm (fun y => (t • P.potential (x₀ + t • y)) (φ y)) 2 μ ≤
        ((δ * M : ℝ≥0) : ℝ≥0∞) * b :=
      eLpNorm_clm_apply_le hV hφ.continuous hφV
        ((hb.comp hTc.continuousOn fun y (hy : y ∈ V) => (hball _ hy).2).const_smul t)
        fun y hy => by
          change ‖t • P.potential (x₀ + t • y)‖ ≤ _
          rw [norm_smul, Real.norm_of_nonneg ht.le, NNReal.coe_mul]
          exact mul_le_mul (min_le_left _ _) (hball _ hy).1.2.le (norm_nonneg _) δ.2
    have e3 : ‖t‖ₑ ≤ δ := by
      rw [Real.eNorm_of_nonneg ht.le, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    calc N ≤ _ := h3
      _ ≤ C * ((a + (δ * N + ((δ * M : ℝ≥0) : ℝ≥0∞) * b)) + δ * b) := by
          gcongr
          have e4 : (fun y => P.symbol (x₀ + t • y) (fderiv ℝ φ y) +
              t • P.potential (x₀ + t • y) (φ y)) =
              (fun y => (P.frozen x₀).symbol (fderiv ℝ φ y)) +
                ((fun y => (P.symbol (x₀ + t • y) - P.symbol x₀) (fderiv ℝ φ y)) +
                  fun y => (t • P.potential (x₀ + t • y)) (φ y)) := by
            funext y
            change _ = P.symbol x₀ _ + ((P.symbol (x₀ + t • y) _ - P.symbol x₀ _) + _)
            rw [← add_assoc, add_sub_cancel]
            rfl
          rw [e4]
          exact (eLpNorm_add_le one_le_two).trans
            (add_le_add le_rfl ((eLpNorm_add_le one_le_two).trans (add_le_add e1 e2)))
      _ = _ := by
          push_cast
          ring
  have hQ : N + (M + 1) * b ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hN, ENNReal.mul_ne_top (by finiteness) hb'⟩
  have h1 : Tendsto (fun δ : ℝ≥0 => (C : ℝ≥0∞) * (a + δ * (N + (M + 1) * b))) (𝓝[>] 0)
      (𝓝 (C * (a + ((0 : ℝ≥0) : ℝ≥0∞) * (N + (M + 1) * b)))) :=
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_coe.2 tendsto_id) (Or.inr hQ))) (Or.inr ENNReal.coe_ne_top)).mono_left
        nhdsWithin_le_nhds
  have h2 := ge_of_tendsto h1 (eventually_nhdsWithin_of_forall key)
  rwa [ENNReal.coe_zero, zero_mul, add_zero] at h2

/-- **For continuous coefficients an operator is elliptic on the open set `Ω` if and only if it is
elliptic at every point of `Ω`.** -/
theorem isEllipticOn_iff_ellipticAt (hΩ : IsOpen Ω) (hS : ContinuousOn P.symbol Ω)
    (hb : ContinuousOn P.potential Ω) : P.IsEllipticOn Ω μ ↔ ∀ x ∈ Ω, P.EllipticAt x μ := by
  refine ⟨fun h x hx => ?_, isEllipticOn_of_ellipticAt hΩ hS hb⟩
  obtain ⟨U, hU, hxU, h1⟩ := h x hx
  exact (h1.mono inter_subset_left).ellipticAt (hU.inter hΩ) ⟨hxU, hx⟩ (hS.mono inter_subset_right)
    (hb.mono inter_subset_right)

end VariableFirstOrder
