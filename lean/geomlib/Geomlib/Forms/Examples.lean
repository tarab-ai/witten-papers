/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Lipschitz
import Geomlib.Forms.Pullback
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Examples for the weak exterior derivative

* On the plane `d(x dy) = dx ∧ dy`, with this sign and this factor (`weak_x_dy`, `not_weak_x_dy`).
* On the line the weak derivative of `|x|` is `sign(x) dx` (`weak_abs`), and the jump function has
  no weak derivative that is a locally integrable form (`not_weak_jump`).
* The pullback of `dx` under `x ↦ x ^ 2` is `2x dx` (`formPullback_sq`).
* For the measure `e^x dx`, which is not a Haar measure, the formula in the definition of
  `HasWeakExtDeriv` holds with `ω = 1` and `η = dx` (`exp_weight`). So the formula says `dω = η`
  only for Haar measures.
-/

open MeasureTheory Set
open ContinuousAlternatingMap (oneWedge oneWedge_apply oneWedge_smul smul_oneWedge
  oneWedge_eq_alternatizeUncurryFin alternatizeUncurryFin alternatizeUncurryFinCLM constOfIsEmpty)

namespace FormExamples

/-- The real number `c` as an alternating map of degree 0. -/
noncomputable def const (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) :
    E [⋀^Fin 0]→L[ℝ] ℝ := constOfIsEmpty ℝ E (Fin 0) c

section Plane

/-- The coordinate form `dx` on the plane. -/
noncomputable def dx : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  oneWedge (ContinuousLinearMap.fst ℝ ℝ ℝ) (const _ 1)

/-- The coordinate form `dy` on the plane. -/
noncomputable def dy : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  oneWedge (ContinuousLinearMap.snd ℝ ℝ ℝ) (const _ 1)

/-- The area form `dx ∧ dy`. -/
noncomputable def dxdy : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  oneWedge (ContinuousLinearMap.fst ℝ ℝ ℝ) dy

theorem dx_apply (v : ℝ × ℝ) : dx ![v] = v.1 := by simp [dx, const, oneWedge_apply]

theorem dy_apply (v : ℝ × ℝ) : dy ![v] = v.2 := by simp [dy, const, oneWedge_apply]

/-- `dx ∧ dy` is the determinant. -/
theorem dxdy_apply (v w : ℝ × ℝ) : dxdy ![v, w] = v.1 * w.2 - v.2 * w.1 := by
  simp [dxdy, dy, const, oneWedge_apply, Fin.sum_univ_two, Fin.removeNth]
  ring

theorem weak_x_dy (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure] :
    HasWeakExtDeriv univ (fun p : ℝ × ℝ => p.1 • dy) (fun _ => dxdy) μ := by
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 • dy) := contDiff_fst.smul contDiff_const
  refine (HasWeakExtDeriv.of_contDiffOn (μ := μ) isOpen_univ hs.contDiffOn).congr
    (fun _ _ => rfl) fun p _ => ?_
  have hf : HasFDerivAt (fun p : ℝ × ℝ => p.1 • dy)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dy) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul_const dy
  change alternatizeUncurryFin (fderiv ℝ (fun p : ℝ × ℝ => p.1 • dy) p) = _
  rw [hf.fderiv]
  exact (oneWedge_eq_alternatizeUncurryFin _ _).symm

theorem not_weak_x_dy (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure] :
    ¬ HasWeakExtDeriv univ (fun p : ℝ × ℝ => p.1 • dy) (fun _ => -dxdy) μ := by
  intro h
  obtain ⟨x, hx⟩ := ((weak_x_dy μ).unique h).exists
  have h1 : dxdy = -dxdy := hx (mem_univ _)
  have h2 : dxdy ![(1, 0), (0, 1)] = -dxdy ![(1, 0), (0, 1)] := by
    conv_lhs => rw [h1]
    rfl
  norm_num [dxdy_apply] at h2

end Plane

section Line

/-- The form `dt` on the line. -/
noncomputable def dt : ℝ [⋀^Fin 1]→L[ℝ] ℝ := oneWedge (ContinuousLinearMap.id ℝ ℝ) (const ℝ 1)

theorem dt_apply (v : Fin 1 → ℝ) : dt v = v 0 := by simp [dt, const, oneWedge_apply]

theorem dt_ne_zero : dt ≠ 0 := fun h => by
  have := congrArg (fun α => α ![1]) h
  simp [dt_apply] at this

theorem smul_const (a c : ℝ) : a • const ℝ c = const ℝ (a * c) := by
  ext
  simp [const]

theorem oneWedge_const (ℓ : ℝ →L[ℝ] ℝ) (c : ℝ) : oneWedge ℓ (const ℝ c) = (ℓ 1 * c) • dt := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h : ℓ (v 0) = v 0 * ℓ 1 := by
    conv_lhs => rw [show v 0 = v 0 • (1 : ℝ) by simp, _root_.map_smul, smul_eq_mul]
  rw [_root_.smul_apply, dt_apply]
  simp only [const, oneWedge_apply]
  simp [h]
  ring

/-- The derivative of a constant function is 0. -/
theorem weak_const (c : ℝ) {U : Set ℝ} (hU : IsOpen U) :
    HasWeakExtDeriv U (fun _ => const ℝ c) (fun _ => 0) volume := by
  refine (HasWeakExtDeriv.of_contDiffOn (μ := volume) hU
    (contDiffOn_const (c := const ℝ c))).congr (fun _ _ => rfl) fun x _ => ?_
  change alternatizeUncurryFinCLM ℝ ℝ ℝ (fderiv ℝ (fun _ => const ℝ c) x) = 0
  rw [fderiv_fun_const]
  exact _root_.map_zero _

/-- The weak derivative of `|x|` is `sign(x) dx`. -/
theorem weak_abs :
    HasWeakExtDeriv univ (fun x : ℝ => const ℝ |x|) (fun x => (SignType.sign x : ℝ) • dt)
      volume := by
  have hL : LocallyLipschitzOn univ fun x : ℝ => |x| := by
    have : LipschitzWith 1 fun x : ℝ => |x| := lipschitzWith_one_norm (E := ℝ)
    exact this.locallyLipschitz.locallyLipschitzOn
  have h := (weak_const 1 isOpen_univ).lipschitz_smul hL
  refine h.congr_ae (Filter.Eventually.of_forall fun x _ => by simp [smul_const]) ?_
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with x hx _
  have h1 : deriv (fun x : ℝ => |x|) x = SignType.sign x := (hasDerivAt_abs hx).deriv
  simp only [smul_zero, add_zero]
  rw [oneWedge_const, mul_one, fderiv_apply_one_eq_deriv, h1]

/-- The jump function. -/
noncomputable def jump (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- The jump function has no weak derivative that is a locally integrable form. (Its derivative in
the sense of distributions is the Dirac measure.) -/
theorem not_weak_jump :
    ¬ ∃ η, HasWeakExtDeriv univ (fun x => const ℝ (jump x)) η volume := by
  rintro ⟨η, h⟩
  -- on both half lines the derivative is 0
  have hp : HasWeakExtDeriv (Ioi 0) (fun x => const ℝ (jump x)) (fun _ => 0) volume :=
    (weak_const 1 isOpen_Ioi).congr (fun x hx => by simp [jump, mem_Ioi.1 hx]) fun _ _ => rfl
  have hn : HasWeakExtDeriv (Iio 0) (fun x => const ℝ (jump x)) (fun _ => 0) volume :=
    (weak_const 0 isOpen_Iio).congr (fun x hx => by simp [jump, not_lt.2 (mem_Iio.1 hx).le])
      fun _ _ => rfl
  have u1 := (h.mono (subset_univ _) isOpen_Ioi).unique hp
  have u2 := (h.mono (subset_univ _) isOpen_Iio).unique hn
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have hη : ∀ᵐ x : ℝ, η x = 0 := by
    filter_upwards [u1, u2, h0] with x a b c
    rcases lt_or_gt_of_ne c with hx | hx
    · exact b hx
    · exact a hx
  -- a test function with the value 1 at 0
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : IsTestFunction univ β := ⟨β.contDiff, β.hasCompactSupport, subset_univ _⟩
  have e := h.integral_smul_eq β hβ
  have e1 : ∫ x, β x • η x = 0 := by
    rw [integral_congr_ae (g := fun _ => 0) (by filter_upwards [hη] with x hx; simp [hx]),
      integral_zero]
  have e2 : ∀ x, oneWedge (fderiv ℝ β x) (const ℝ (jump x)) =
      (Ioi (0 : ℝ)).indicator (deriv β) x • dt := by
    intro x
    rw [oneWedge_const, fderiv_apply_one_eq_deriv]
    by_cases hx : 0 < x <;> simp [jump, hx]
  simp_rw [e1, e2] at e
  rw [integral_smul_const, integral_indicator measurableSet_Ioi,
    HasCompactSupport.integral_Ioi_deriv_eq (β.contDiff (n := 1)) β.hasCompactSupport 0,
    show β 0 = 1 from β.one_of_mem_closedBall (by simp [β])] at e
  simp at e
  exact dt_ne_zero e.symm

/-- The pullback of `dx` under `x ↦ x ^ 2` is `2x dx`. -/
theorem formPullback_sq (x : ℝ) :
    formPullback (fun x : ℝ => x ^ 2) (fun _ => dt) x = (2 * x) • dt := by
  ext
  simp [formPullback_apply, dt_apply]

/-- For the measure `e^x dx` the formula in the definition of `HasWeakExtDeriv` holds with `ω = 1`
and `η = dx`. This is why `HasWeakExtDeriv` admits only Haar measures. -/
theorem exp_weight {φ : ℝ → ℝ} (hφ : IsTestFunction univ φ) :
    ∫ x, φ x • dt ∂(volume.withDensity fun x => ENNReal.ofReal (Real.exp x)) =
      -∫ x, oneWedge (fderiv ℝ φ x) (const ℝ 1)
        ∂(volume.withDensity fun x => ENNReal.ofReal (Real.exp x)) := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp x) :=
    Real.continuous_exp.measurable.ennreal_ofReal
  have hsm : ContDiff ℝ 1 fun x : ℝ => Real.exp x • const ℝ 1 :=
    Real.contDiff_exp.smul contDiff_const
  have hd : ∀ x, extDeriv (fun x : ℝ => Real.exp x • const ℝ 1) x = Real.exp x • dt := by
    intro x
    have hf : HasFDerivAt (fun x : ℝ => Real.exp x • const ℝ 1)
        ((Real.exp x • ContinuousLinearMap.id ℝ ℝ).smulRight (const ℝ 1)) x := by
      convert (Real.hasDerivAt_exp x).hasFDerivAt.smul_const (const ℝ 1) using 2
      ext
      simp
    change alternatizeUncurryFin (fderiv ℝ (fun x : ℝ => Real.exp x • const ℝ 1) x) = _
    rw [hf.fderiv, ← oneWedge_eq_alternatizeUncurryFin, smul_oneWedge]
    rfl
  have e := (HasWeakExtDeriv.of_contDiffOn (μ := volume) isOpen_univ
    hsm.contDiffOn).integral_smul_eq φ hφ
  simp_rw [hd, oneWedge_smul] at e
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp),
    integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [← e]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => smul_comm _ _ _)

end Line

end FormExamples
