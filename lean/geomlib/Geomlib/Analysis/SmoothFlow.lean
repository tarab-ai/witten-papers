/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The local flow of a smooth vector field is smooth

The solution of `x' = f(x)`, as a function of the time and of the initial value, is of class `C^∞`.
The proof uses the implicit function theorem in the Banach space `C([0, 1], E)`: the solutions of
`α(t) = x + ε ∫₀ᵗ f(α)` are the zeros of a smooth function of `x`, `ε` and `α`, whose derivative in
`α` is the identity for `ε = 0`.

## Main definitions

* `ContinuousMap.postcomp f hf`: the operator `α ↦ f ∘ α` on `C(K, E)`.
* `ContinuousMap.pointwiseApplyL`: the bilinear operator `(A, h) ↦ (t ↦ A(t) h(t))`.
* `ContinuousMap.primitiveL`: the operator `α ↦ ∫₀ᵗ α` on `C([0, 1], E)`.

## Main statements

* `ContinuousMap.contDiff_postcomp`: if `f` is smooth, then so is `α ↦ f ∘ α`.
* `ContDiff.eventually_contDiffAt_implicitFunction`: the implicit function of a smooth function is
  smooth in a neighbourhood of the base point.
* `ContDiffOn.exists_contDiff_eventuallyEq`: a smooth function on an open set agrees near a point
  with a smooth function on the whole space.
* `exists_contDiffAt_solution`: the solutions as a smooth function with values in `C([0, 1], E)`.
* `exists_contDiffOn_flow`: the local flow is smooth in the time and in the initial value.

## References

* J. Robbin, *On the existence theorem for differential equations*, Proc. AMS 19 (1968).
-/

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

noncomputable section

universe u v

section postcomp

variable {K : Type v} [TopologicalSpace K] [CompactSpace K]
  {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace ContinuousMap

/-- `A ↦ (h ↦ (t ↦ A(t) h(t)))`. -/
def pointwiseApplyL : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(K, E →L[ℝ] F)) (h : C(K, E)) =>
        (⟨fun t => A t (h t), A.continuous.clm_apply h.continuous⟩ : C(K, F)))
      (fun A B h => by ext t; simp) (fun c A h => by ext t; simp)
      (fun A h h' => by ext t; simp) (fun c A h => by ext t; simp)) 1 fun A h => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    exact ((A t).le_opNorm (h t)).trans (mul_le_mul (A.norm_coe_le_norm t) (h.norm_coe_le_norm t)
      (norm_nonneg _) (norm_nonneg _))

theorem pointwiseApplyL_apply (A : C(K, E →L[ℝ] F)) (h : C(K, E)) (t : K) :
    pointwiseApplyL A h t = A t (h t) := rfl

/-- The operator `α ↦ f ∘ α`. -/
def postcomp (f : E → F) (hf : Continuous f) (α : C(K, E)) : C(K, F) :=
  ⟨fun t => f (α t), hf.comp α.continuous⟩

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem postcomp_eq_comp (f : E → F) (hf : Continuous f) (α : C(K, E)) :
    postcomp f hf α = (⟨f, hf⟩ : C(E, F)).comp α := rfl

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_postcomp_of_continuous {f : E → F} (hf : Continuous f) :
    Continuous (postcomp (K := K) f hf) := ContinuousMap.continuous_postcomp ⟨f, hf⟩

/-- The derivative of `α ↦ f ∘ α` at `α` is `h ↦ (t ↦ f'(α(t)) h(t))`. -/
theorem hasFDerivAt_postcomp {f : E → F} {f' : E → E →L[ℝ] F} (hf : ∀ x, HasFDerivAt f (f' x) x)
    (hf' : Continuous f') (α : C(K, E)) :
    HasFDerivAt (postcomp f (continuous_iff_continuousAt.2 fun x => (hf x).continuousAt))
      (pointwiseApplyL (postcomp f' hf' α)) α := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1
    ((continuous_postcomp_of_continuous (K := K) hf').continuousAt (x := α)) ε hε
  filter_upwards [ball_mem_nhds (0 : C(K, E)) hδ] with h₀ hh
  rw [mem_ball_zero_iff] at hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  have h1 : ∀ x ∈ segment ℝ (α t) (α t + h₀ t), ‖f' x - f' (α t)‖ ≤ ε := by
    rintro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have h2 : dist (α + s • h₀) α < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hh
    have h3 := ((postcomp f' hf' (α + s • h₀) - postcomp f' hf' α).norm_coe_le_norm t).trans
      (dist_eq_norm (postcomp f' hf' (α + s • h₀)) _ ▸ (h h2).le)
    simpa [postcomp] using h3
  have h4 := (convex_segment (α t) (α t + h₀ t)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x _ => (hf x).hasFDerivWithinAt) h1 (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  rw [add_sub_cancel_left] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (h₀.norm_coe_le_norm t) hε.le)

/-- The operator `α ↦ f ∘ α` is of class `C^m` if `f` is. -/
theorem contDiff_postcomp_nat (m : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ m f), ContDiff ℝ m (postcomp (K := K) f hf.continuous) := by
  induction m with
  | zero => exact fun hf => contDiff_zero.2 (continuous_postcomp_of_continuous hf.continuous)
  | succ m ih =>
    intro F _ _ f hf
    have h1 : ContDiff ℝ m (fderiv ℝ f) :=
      ContDiff.fderiv_right (m := m) (n := (m + 1 : ℕ)) hf (by norm_cast)
    have h2 : ∀ x, HasFDerivAt f (fderiv ℝ f x) x := fun x =>
      (hf.differentiable (by simp) x).hasFDerivAt
    refine (contDiff_succ_iff_hasFDerivAt (n := m)).2
      ⟨fun α => pointwiseApplyL (postcomp (fderiv ℝ f) h1.continuous α), ?_, fun α =>
        hasFDerivAt_postcomp h2 h1.continuous α⟩
    exact ContDiff.comp (g := fun A : C(K, E →L[ℝ] F) => pointwiseApplyL A)
      (ContinuousLinearMap.contDiff _) (ih h1)

/-- **The operator `α ↦ f ∘ α` on `C(K, E)` is smooth.** -/
theorem contDiff_postcomp {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (postcomp (K := K) f hf.continuous) :=
  contDiff_infty.2 fun m => contDiff_postcomp_nat m (contDiff_infty.1 hf m)

end ContinuousMap

end postcomp

section implicit

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The implicit function of a smooth function is smooth in a neighbourhood, not only at the base
point. -/
theorem ContDiff.eventually_contDiffAt_implicitFunction {f : E₁ × E₂ → F} (hf : ContDiff ℝ ∞ f)
    {u : E₁ × E₂} (hu : (fderiv ℝ f u ∘L .inr ℝ E₁ E₂).IsInvertible) :
    ∀ᶠ z in 𝓝 u.1, ContDiffAt ℝ ∞ (hf.contDiffAt.implicitFunction (by simp) hu) z ∧
      f (z, hf.contDiffAt.implicitFunction (by simp) hu z) = f u := by
  set ψ := hf.contDiffAt.implicitFunction (u := u) (by simp) hu with hψ
  have h0 : ψ u.1 = u.2 := hf.contDiffAt.implicitFunction_apply_self (by simp) hu
  have hc : ∀ᶠ z in 𝓝 u.1, ContinuousAt ψ z := by
    have h1 : ContDiffAt ℝ 1 ψ u.1 :=
      (hf.contDiffAt.contDiffAt_implicitFunction (by simp) hu).of_le (by simp)
    exact (h1.eventually (by simp)).mono fun z hz => hz.continuousAt
  have hinv : ∀ᶠ z in 𝓝 u.1, (fderiv ℝ f (z, ψ z) ∘L .inr ℝ E₁ E₂).IsInvertible := by
    have h1 : ContinuousAt (fun z => fderiv ℝ f (z, ψ z) ∘L .inr ℝ E₁ E₂) u.1 := by
      have h2 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
      exact (h2.continuousAt.comp (continuousAt_id.prodMk hc.self_of_nhds)).clm_comp
        continuousAt_const
    obtain ⟨A, hA⟩ := hu
    have h3 : range ((↑) : (E₂ ≃L[ℝ] F) → E₂ →L[ℝ] F) ∈
        𝓝 (fderiv ℝ f (u.1, ψ u.1) ∘L .inr ℝ E₁ E₂) := by
      rw [h0, Prod.mk.eta, ← hA]
      exact A.nhds
    exact (h1.eventually h3).mono fun z hz => hz
  have heq : ∀ᶠ z in 𝓝 u.1, f (z, ψ z) = f u :=
    hf.contDiffAt.eventually_apply_implicitFunction (by simp) hu
  filter_upwards [heq.eventually_nhds, hc, hinv] with z hz hcz hiz
  refine ⟨?_, hz.self_of_nhds⟩
  have h1 := hf.contDiffAt.contDiffAt_implicitFunction (u := (z, ψ z)) (n := ∞) (by simp) hiz
  refine h1.congr_of_eventuallyEq ?_
  have h2 := hf.contDiffAt.eventually_apply_eq_iff_implicitFunction (u := (z, ψ z)) (n := ∞)
    (by simp) hiz
  have h3 : Tendsto (fun y => (y, ψ y)) (𝓝 z) (𝓝 (z, ψ z)) := continuousAt_id.prodMk hcz
  filter_upwards [h3.eventually h2, hz] with y hy hy2
  exact (hy.1 (hy2.trans hz.self_of_nhds.symm)).symm

end implicit

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `α ↦ ∫₀ᵗ α` on `C([0, 1], E)`. -/
def ContinuousMap.primitiveL : C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) :=
  LinearMap.mkContinuous
    { toFun := fun α => ⟨fun t => ∫ s in (0 : ℝ)..t, IccExtend zero_le_one α s, by
        have : Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t, IccExtend zero_le_one α s :=
          intervalIntegral.continuous_primitive
            (fun a b => (α.continuous.Icc_extend').intervalIntegrable a b) 0
        exact this.comp continuous_subtypeVal⟩
      map_add' := fun α β => by
        ext t
        exact intervalIntegral.integral_add ((α.continuous.Icc_extend').intervalIntegrable _ _)
          ((β.continuous.Icc_extend').intervalIntegrable _ _)
      map_smul' := fun c α => by
        ext t
        exact intervalIntegral.integral_smul c _ } 1 fun α => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖α‖) fun s _ =>
      α.norm_coe_le_norm _).trans ?_
    rw [sub_zero, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_right (norm_nonneg _) t.2.2

theorem ContinuousMap.primitiveL_apply (α : C(Icc (0 : ℝ) 1, E)) (t : Icc (0 : ℝ) 1) :
    ContinuousMap.primitiveL α t = ∫ s in (0 : ℝ)..t, IccExtend zero_le_one α s := rfl

variable [CompleteSpace E]

/-- **The solutions of `α(t) = x + ε ∫₀ᵗ f(α)` as a smooth function of `x` and `ε`**, with values in
`C([0, 1], E)`, and their uniqueness near the constant `x₀`. -/
theorem exists_contDiffAt_solution {f : E → E} (hf : ContDiff ℝ ∞ f) (x₀ : E) :
    ∃ ψ : E × ℝ → C(Icc (0 : ℝ) 1, E),
      ψ (x₀, 0) = ContinuousMap.const _ x₀ ∧
      (∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), ContDiffAt ℝ ∞ ψ z ∧ ∀ t : Icc (0 : ℝ) 1, ψ z t = z.1 + z.2 •
        ∫ s in (0 : ℝ)..t, f (IccExtend zero_le_one (ψ z) s)) ∧
      ∀ᶠ v in 𝓝 ((x₀, (0 : ℝ)), ContinuousMap.const (Icc (0 : ℝ) 1) x₀),
        (∀ t : Icc (0 : ℝ) 1, v.2 t = v.1.1 + v.1.2 •
          ∫ s in (0 : ℝ)..t, f (IccExtend zero_le_one v.2 s)) → ψ v.1 = v.2 := by
  let G : (E × ℝ) × C(Icc (0 : ℝ) 1, E) → C(Icc (0 : ℝ) 1, E) := fun v =>
    v.2 - ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1) v.1.1 -
      v.1.2 • ContinuousMap.primitiveL (ContinuousMap.postcomp f hf.continuous v.2)
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun v : (E × ℝ) × C(Icc (0 : ℝ) 1, E) =>
        ContinuousMap.primitiveL (ContinuousMap.postcomp f hf.continuous v.2) :=
      ContinuousMap.primitiveL.contDiff.comp
        ((ContinuousMap.contDiff_postcomp hf).comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun v : (E × ℝ) × C(Icc (0 : ℝ) 1, E) =>
        ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1) v.1.1 :=
      (ContinuousLinearMap.contDiff _).comp (contDiff_fst.comp contDiff_fst)
    exact (contDiff_snd.sub h2).sub ((contDiff_snd.comp contDiff_fst).smul h1)
  have hG0 : ∀ v, G v = 0 ↔ ∀ t : Icc (0 : ℝ) 1, v.2 t = v.1.1 + v.1.2 •
      ∫ s in (0 : ℝ)..t, f (IccExtend zero_le_one v.2 s) := fun v => by
    have h1 : ∀ t : Icc (0 : ℝ) 1, G v t = v.2 t - (v.1.1 + v.1.2 •
        ∫ s in (0 : ℝ)..t, f (IccExtend zero_le_one v.2 s)) := fun t => by
      rw [← sub_sub]
      rfl
    rw [ContinuousMap.ext_iff]
    exact forall_congr' fun t => by rw [h1 t, zero_apply, sub_eq_zero]
  set u : (E × ℝ) × C(Icc (0 : ℝ) 1, E) := ((x₀, 0), ContinuousMap.const _ x₀) with hu
  have hGu : G u = 0 := (hG0 u).2 fun t => by simp [hu]
  have hinv : (fderiv ℝ G u ∘L .inr ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)).IsInvertible := by
    have h1 : HasFDerivAt (fun α : C(Icc (0 : ℝ) 1, E) => G (u.1, α))
        (fderiv ℝ G u ∘L .inr ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)) u.2 :=
      (hG.differentiable (by simp) u).hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2)
    have h2 : HasFDerivAt (fun α : C(Icc (0 : ℝ) 1, E) => G (u.1, α))
        (ContinuousLinearMap.id ℝ _) u.2 := by
      have : (fun α : C(Icc (0 : ℝ) 1, E) => G (u.1, α)) = fun α =>
          α - ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1) x₀ := by
        funext α
        simp [G, hu]
      rw [this]
      exact (hasFDerivAt_id _).sub_const _
    rw [h1.unique h2]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  refine ⟨hG.contDiffAt.implicitFunction (by simp) hinv,
    hG.contDiffAt.implicitFunction_apply_self (by simp) hinv, ?_, ?_⟩
  · filter_upwards [hG.eventually_contDiffAt_implicitFunction hinv] with z hz
    exact ⟨hz.1, (hG0 _).1 (hz.2.trans hGu)⟩
  · filter_upwards [hG.contDiffAt.eventually_apply_eq_iff_implicitFunction (n := ∞) (by simp) hinv]
      with v hv h
    exact hv.1 (((hG0 v).2 h).trans hGu.symm)

omit [CompleteSpace E] in
/-- A function that is smooth on an open set agrees near a point of it with a smooth function on the
whole space. -/
theorem ContDiffOn.exists_contDiff_eventuallyEq [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set E} {f : E → F} (hf : ContDiffOn ℝ ∞ f O)
    (hO : IsOpen O) {x₀ : E} (hx : x₀ ∈ O) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x₀] f := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hx)
  let β : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨fun x => β x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases h : x ∈ O
    · exact β.contDiff.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds h))
    · have h1 : x ∉ tsupport β := fun h2 => h (hrO (β.tsupport_eq ▸ h2))
      refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  · filter_upwards [β.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]

/-- `r ↦ α(s r)` for `s` in `[0, 1]`. -/
private def rescale (α : C(Icc (0 : ℝ) 1, E)) (s : Icc (0 : ℝ) 1) : C(Icc (0 : ℝ) 1, E) :=
  ⟨fun r => α (s * r), α.continuous.comp (continuous_const.mul continuous_id)⟩

/-- **The local flow of a smooth vector field on the whole space**, with values in a given
neighbourhood of the initial value. -/
private theorem exists_flow_aux {f : E → E} (hf : ContDiff ℝ ∞ f) (x₀ : E) {W : Set E}
    (hW : W ∈ 𝓝 x₀) : ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∃ δ > 0, ∃ φ : E × ℝ → E,
      ContDiffOn ℝ ∞ φ (U ×ˢ Ioo (-δ) δ) ∧ ∀ x ∈ U, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-δ) δ,
        φ (x, t) ∈ W ∧ HasDerivAt (fun s => φ (x, s)) (f (φ (x, t))) t := by
  obtain ⟨ψ, h0, h1, h2⟩ := exists_contDiffAt_solution hf x₀
  have hψ0 : ContinuousAt ψ (x₀, 0) := h1.self_of_nhds.1.continuousAt
  -- a neighbourhood in which everything holds
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h2
  obtain ⟨ρ, hρ, hρB⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨ρ', hρ', hρW⟩ := Metric.mem_nhds_iff.1 hW
  have h3 : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), dist (ψ z) (ContinuousMap.const _ x₀) < min ρ ρ' := by
    have := hψ0.eventually (ball_mem_nhds _ (lt_min hρ hρ'))
    rwa [h0] at this
  obtain ⟨U₀, hU₀, V, hV, hUV⟩ := mem_nhds_prod_iff.1 ((h1.and hA).and h3)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hδV
  have key : ∀ x ∈ interior U₀, ∀ t ∈ Ioo (-δ) δ, ContDiffAt ℝ ∞ ψ (x, t) ∧
      (∀ r : Icc (0 : ℝ) 1, ψ (x, t) r = x + t •
        ∫ s in (0 : ℝ)..r, f (IccExtend zero_le_one (ψ (x, t)) s)) ∧ (x, t) ∈ A ∧
      dist (ψ (x, t)) (ContinuousMap.const _ x₀) < min ρ ρ' := fun x hx t ht => by
    have h4 := hUV (mk_mem_prod (interior_subset hx) (hδV ht))
    exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩
  let one : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  -- the solution for the parameter `t` is a reparametrisation of the flow
  have hs : ∀ x ∈ interior U₀, ∀ t ∈ Ioo (-δ) δ, ∀ s : Icc (0 : ℝ) 1,
      ψ (x, t) s = ψ (x, t * s) one := by
    intro x hx t ht s
    have hts : t * s ∈ Ioo (-δ) δ := by
      rw [mem_Ioo, ← abs_lt] at ht ⊢
      rw [abs_mul, abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_right (abs_nonneg t) s.2.2).trans_lt ht
    obtain ⟨-, h4, -, h5⟩ := key x hx t ht
    have h6 : rescale (ψ (x, t)) s ∈ B := hρB <| by
      refine mem_ball.2 (lt_of_le_of_lt ?_ (h5.trans_le (min_le_left _ _)))
      exact (ContinuousMap.dist_le dist_nonneg).2 fun r =>
        ContinuousMap.dist_apply_le_dist (f := ψ (x, t)) (g := ContinuousMap.const _ x₀) (s * r)
    have h7 := hAB (mk_mem_prod (key x hx _ hts).2.2.1 h6) fun r => by
      change ψ (x, t) (s * r) = x + (t * s) • _
      rw [h4 (s * r), mul_smul]
      congr 2
      have h8 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := (r : ℝ))
        (fun σ => f (IccExtend zero_le_one (ψ (x, t)) σ)) (s : ℝ)
      rw [mul_zero] at h8
      refine h8.symm.trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le r.2.1] at hσ
      have h9 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans r.2.2⟩
      have h10 : IccExtend zero_le_one (ψ (x, t)) (s * σ) = ψ (x, t) (s * ⟨σ, h9⟩) :=
        IccExtend_of_mem zero_le_one _ (s * ⟨σ, h9⟩ : Icc (0 : ℝ) 1).2
      exact congrArg f (h10.trans (IccExtend_of_mem zero_le_one (rescale (ψ (x, t)) s) h9).symm)
    have h8 := congrArg (fun α : C(Icc (0 : ℝ) 1, E) => α one) h7
    refine Eq.trans ?_ h8.symm
    change _ = ψ (x, t) (s * one)
    exact congrArg _ (mul_one s).symm
  have hcd : ∀ x ∈ interior U₀, ∀ t ∈ Ioo (-δ) δ,
      ContDiffAt ℝ ∞ (fun z => ψ z one) (x, t) := fun x hx t ht => by
    have h4 : ContDiff ℝ ∞ (ContinuousMap.evalCLM ℝ one : C(Icc (0 : ℝ) 1, E) →L[ℝ] E) :=
      ContinuousLinearMap.contDiff _
    exact h4.contDiffAt.comp (x, t) (key x hx t ht).1
  refine ⟨interior U₀, isOpen_interior, mem_interior_iff_mem_nhds.2 hU₀, δ, hδ,
    fun z => ψ z one, fun z hz => (hcd z.1 hz.1 z.2 hz.2).contDiffWithinAt, fun x hx => ⟨?_, ?_⟩⟩
  · have h4 := (key x hx 0 ⟨neg_lt_zero.2 hδ, hδ⟩).2.1 one
    rwa [zero_smul, add_zero] at h4
  · intro t ht
    refine ⟨hρW ?_, ?_⟩
    · exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := ψ (x, t))
        (g := ContinuousMap.const _ x₀) one) ((key x hx t ht).2.2.2.trans_le (min_le_right _ _))
    -- the integral equation
    have hint : ∀ τ ∈ Ioo (-δ) δ, ψ (x, τ) one = x + ∫ σ in (0 : ℝ)..τ, f (ψ (x, σ) one) := by
      intro τ hτ
      rw [(key x hx τ hτ).2.1 one]
      congr 1
      have h8 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun σ => f (ψ (x, σ) one)) τ
      rw [mul_zero, mul_one] at h8
      rw [← h8]
      congr 1
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le zero_le_one] at hσ
      rw [IccExtend_of_mem _ _ hσ, hs x hx τ hτ ⟨σ, hσ⟩]
    have hcont : ContinuousOn (fun σ => f (ψ (x, σ) one)) (Ioo (-δ) δ) := fun σ hσ =>
      (hf.continuous.continuousAt.comp ((hcd x hx σ hσ).continuousAt.comp
        (Continuous.prodMk_right x).continuousAt)).continuousWithinAt
    have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
    have h4 : HasDerivAt (fun τ => ∫ σ in (0 : ℝ)..τ, f (ψ (x, σ) one)) (f (ψ (x, t) one)) t := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact (hcont.mono (ordConnected_Ioo.uIcc_subset h0δ ht)).intervalIntegrable
      · exact hcont.stronglyMeasurableAtFilter isOpen_Ioo _ ht
      · exact hcont.continuousAt (isOpen_Ioo.mem_nhds ht)
    refine (h4.const_add x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ using hint τ hτ

omit [CompleteSpace E] in
/-- **The local flow of a smooth vector field is smooth** in the time and in the initial value. -/
theorem exists_contDiffOn_flow [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O) {f : E → E}
    (hf : ContDiffOn ℝ ∞ f O) {x₀ : E} (hx : x₀ ∈ O) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∃ δ > 0, ∃ φ : E × ℝ → E,
      ContDiffOn ℝ ∞ φ (U ×ˢ Ioo (-δ) δ) ∧ ∀ x ∈ U, φ (x, 0) = x ∧ ∀ t ∈ Ioo (-δ) δ,
        φ (x, t) ∈ O ∧ HasDerivAt (fun s => φ (x, s)) (f (φ (x, t))) t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨g, hg, hgf⟩ := hf.exists_contDiff_eventuallyEq hO hx
  obtain ⟨U, hU, hxU, δ, hδ, φ, h1, h2⟩ := exists_flow_aux hg x₀
    (hgf.and (hO.mem_nhds hx))
  refine ⟨U, hU, hxU, δ, hδ, φ, h1, fun x hx => ⟨(h2 x hx).1, fun t ht => ?_⟩⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := (h2 x hx).2 t ht
  exact ⟨h4, h3 ▸ h5⟩

end
