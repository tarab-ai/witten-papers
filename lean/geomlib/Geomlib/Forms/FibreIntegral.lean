/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Cone
import Geomlib.Forms.Pullback

/-!
# Integration of forms over the interval `[0, 1]`

Let `β` be a form of degree `n + 1` on `ℝ × E`, near `[0, 1] × D` with `D ⊆ E` open. The form
`fibreIntegral β` of degree `n` on `D` is the integral over `t ∈ [0, 1]` of the restriction of
`ι_{∂/∂t} β` to the slice `{t} × E`.

* `contDiffOn_fibreIntegral`: if `β` is of class `C^k`, then `fibreIntegral β` is.
* `extDeriv_fibreIntegral_add_fibreIntegral_extDeriv`: **the homotopy formula**
  `d (∫ β) + ∫ dβ = i₁^* β - i₀^* β` for the slices `i_t x = (t, x)`. The boundary terms come from
  Cartan's formula in one point, `ContinuousAlternatingMap.alternatizeUncurryFin_add_curryLeft`.
* `fibreIntegral_extDeriv_zero`: the formula in degree 0, `∫ df = f(1, ·) - f(0, ·)`.
-/

open Set MeasureTheory ContinuousAlternatingMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ}

variable (E F n) in
/-- The restriction of `ι_{∂/∂t} α` to the vectors `(0, v)`, for an alternating map `α` on
`ℝ × E`. -/
noncomputable def fibreCLM : (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] F →L[ℝ] E [⋀^Fin n]→L[ℝ] F :=
  compContinuousLinearMapCLM (.inr ℝ ℝ E) ∘L
    ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin n]→L[ℝ] F) ((1, 0) : ℝ × E) ∘L
      (curryLeftLI (𝕜 := ℝ)).toContinuousLinearMap

theorem fibreCLM_eq (α : (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] F) :
    fibreCLM E F n α = (α.curryLeft (1, 0)).compContinuousLinearMap (.inr ℝ ℝ E) := rfl

theorem fibreCLM_apply (α : (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] F) (v : Fin n → E) :
    fibreCLM E F n α v = α (Matrix.vecCons (1, 0) fun i => (0, v i)) := rfl

/-- **Integration over the interval `[0, 1]`**: a form of degree `n + 1` on `ℝ × E` gives a form of
degree `n` on `E`. -/
noncomputable def fibreIntegral (β : ℝ × E → (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    E [⋀^Fin n]→L[ℝ] F :=
  ∫ t in Icc (0 : ℝ) 1, fibreCLM E F n (β (t, x))

variable {β : ℝ × E → (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] F} {D : Set E} {W : Set (ℝ × E)} {x : E}

theorem contDiffOn_fibreIntegral (hD : IsOpen D) (hDW : Icc (0 : ℝ) 1 ×ˢ D ⊆ W) {k : ℕ∞}
    (hβ : ContDiffOn ℝ k β W) : ContDiffOn ℝ k (fibreIntegral β) D := by
  refine ContDiffOn.parametric_integral (f := fun x t => fibreCLM E F n (β (t, x))) hD
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) subset_rfl ?_ (by simp)
  exact (fibreCLM E F n).contDiff.comp_contDiffOn
    (hβ.comp (f := fun p : E × ℝ => (p.2, p.1)) (by fun_prop) fun p hp => hDW ⟨hp.2, hp.1⟩)

/-- The alternatization commutes with the pullback under a linear map. -/
theorem ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousLinearMap {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (A : E' →L[ℝ] E' [⋀^Fin n]→L[ℝ] F) (f : E →L[ℝ] E') :
    alternatizeUncurryFin (compContinuousLinearMapCLM f ∘L A ∘L f) =
      (alternatizeUncurryFin A).compContinuousLinearMap f := by
  ext v
  simp only [alternatizeUncurryFin_apply, compContinuousLinearMap_apply]
  rfl

/-- The integrand of `d (∫ β) + ∫ dβ` is the derivative of `t ↦ i_t^* β`. -/
private theorem alternatize_fibre_add (A : ℝ × E →L[ℝ] (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] F) :
    alternatizeUncurryFin (fibreCLM E F n ∘L A ∘L .inr ℝ ℝ E) +
      fibreCLM E F (n + 1) (alternatizeUncurryFin A) =
        (A (1, 0)).compContinuousLinearMap (.inr ℝ ℝ E) := by
  let L : ℝ × E →L[ℝ] (ℝ × E) [⋀^Fin n]→L[ℝ] F :=
    ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin n]→L[ℝ] F) ((1, 0) : ℝ × E) ∘L
      (curryLeftLI (𝕜 := ℝ)).toContinuousLinearMap ∘L A
  have h1 := alternatizeUncurryFin_add_curryLeft A (1, 0) L fun v => rfl
  rw [fibreCLM_eq, ← h1]
  exact congrArg (· + _) (alternatizeUncurryFin_compContinuousLinearMap L (.inr ℝ ℝ E))

section formula

variable (hD : IsOpen D) (hW : IsOpen W) (hDW : Icc (0 : ℝ) 1 ×ˢ D ⊆ W) (hx : x ∈ D)
include hW hDW hx

/-- The integral of the derivative of `t ↦ i_t^* β`. -/
private theorem integral_fderiv_slice [CompleteSpace F] {m : ℕ}
    {β : ℝ × E → (ℝ × E) [⋀^Fin m]→L[ℝ] F} (hβ : ContDiffOn ℝ 1 β W) :
    ∫ t in Icc (0 : ℝ) 1, (fderiv ℝ β (t, x) (1, 0)).compContinuousLinearMap (.inr ℝ ℝ E) =
      (β (1, x)).compContinuousLinearMap (.inr ℝ ℝ E) -
        (β (0, x)).compContinuousLinearMap (.inr ℝ ℝ E) := by
  let S : (ℝ × E) [⋀^Fin m]→L[ℝ] F →L[ℝ] E [⋀^Fin m]→L[ℝ] F :=
    compContinuousLinearMapCLM (.inr ℝ ℝ E)
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ W := fun t ht => hDW ⟨ht, hx⟩
  have h2 : ContinuousOn (fun t => S (fderiv ℝ β (t, x) (1, 0))) (Icc 0 1) :=
    S.continuous.comp_continuousOn (((hβ.continuousOn_fderiv_of_isOpen hW le_rfl).comp
      (f := fun t : ℝ => (t, x)) (by fun_prop) h1).clm_apply continuousOn_const)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => S (β (t, x))) (f' := fun t => S (fderiv ℝ β (t, x) (1, 0))) ?_ ?_
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    have h3 : HasDerivAt (fun t : ℝ => (t, x)) ((1, 0) : ℝ × E) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact S.hasFDerivAt.comp_hasDerivAt t (((hβ.differentiableOn one_ne_zero).differentiableAt
      (hW.mem_nhds (h1 t ht))).hasFDerivAt.comp_hasDerivAt t h3)
  · rw [← uIcc_of_le (zero_le_one' ℝ)] at h2
    exact h2.intervalIntegrable

include hD

/-- **The homotopy formula** `d (∫ β) + ∫ dβ = i₁^* β - i₀^* β` for a form `β` of class `C¹` and
positive degree near `[0, 1] × D`. -/
theorem extDeriv_fibreIntegral_add_fibreIntegral_extDeriv [CompleteSpace F]
    (hβ : ContDiffOn ℝ 1 β W) :
    extDeriv (fibreIntegral β) x + fibreIntegral (extDeriv β) x =
      (β (1, x)).compContinuousLinearMap (.inr ℝ ℝ E) -
        (β (0, x)).compContinuousLinearMap (.inr ℝ ℝ E) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ W := fun t ht => hDW ⟨ht, hx⟩
  let G (t : ℝ) : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F := fibreCLM E F n ∘L fderiv ℝ β (t, x) ∘L .inr ℝ ℝ E
  have hc := (hβ.continuousOn_fderiv_of_isOpen hW le_rfl).comp (f := fun t : ℝ => (t, x))
    (by fun_prop) h1
  have h2 : IntegrableOn G (Icc 0 1) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    exact continuousOn_const.clm_comp (hc.clm_comp continuousOn_const)
  have h3 : fderiv ℝ (fibreIntegral β) x = ∫ t in Icc (0 : ℝ) 1, G t := by
    have h4 : ContDiffOn ℝ 1 (fun x t => fibreCLM E F n (β (t, x))).uncurry (D ×ˢ Icc (0 : ℝ) 1) :=
      (fibreCLM E F n).contDiff.comp_contDiffOn
        (hβ.comp (f := fun p : E × ℝ => (p.2, p.1)) (by fun_prop) fun p hp => hDW ⟨hp.2, hp.1⟩)
    refine (hasFDerivAt_integral_of_contDiffOn (hD.mem_nhds hx) isCompact_Icc (by simp) subset_rfl
      h4).fderiv.trans (setIntegral_congr_fun measurableSet_Icc fun t ht => ?_)
    have h5 : HasFDerivAt (fun x : E => (t, x)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      hasFDerivAt_prodMk_right t x
    exact ((fibreCLM E F n).hasFDerivAt.comp x (((hβ.differentiableOn one_ne_zero).differentiableAt
      (hW.mem_nhds (h1 t ht))).hasFDerivAt.comp x h5)).fderiv
  have h6 := (alternatizeUncurryFinCLM ℝ E F).integrable_comp h2
  have h7 : IntegrableOn (fun t => fibreCLM E F (n + 1) (extDeriv β (t, x))) (Icc 0 1) :=
    (((fibreCLM E F (n + 1)).continuous.comp (alternatizeUncurryFinCLM ℝ (ℝ × E) F).continuous
      ).comp_continuousOn hc).integrableOn_compact isCompact_Icc
  have h8 : extDeriv (fibreIntegral β) x =
      ∫ t in Icc (0 : ℝ) 1, alternatizeUncurryFinCLM ℝ E F (G t) := by
    rw [ContinuousLinearMap.integral_comp_comm _ h2, ← h3]
    rfl
  rw [h8, fibreIntegral, ← integral_add h6 h7, ← integral_fderiv_slice hW hDW hx hβ]
  exact integral_congr_ae (.of_forall fun t => alternatize_fibre_add (fderiv ℝ β (t, x)))

omit hD in
/-- **The homotopy formula in degree 0**: `∫ df = f(1, ·) - f(0, ·)`. -/
theorem fibreIntegral_extDeriv_zero [CompleteSpace F] {f : ℝ × E → (ℝ × E) [⋀^Fin 0]→L[ℝ] F}
    (hf : ContDiffOn ℝ 1 f W) :
    fibreIntegral (extDeriv f) x = (f (1, x)).compContinuousLinearMap (.inr ℝ ℝ E) -
      (f (0, x)).compContinuousLinearMap (.inr ℝ ℝ E) := by
  rw [← integral_fderiv_slice hW hDW hx hf]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [fibreCLM_eq, extDeriv, curryLeft_alternatizeUncurryFin_zero]

end formula
