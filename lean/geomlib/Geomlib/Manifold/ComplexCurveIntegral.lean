/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.HermitianCurve
import Geomlib.Manifold.Star.ChangeOfVariables
import Geomlib.Manifold.Star.Stokes

/-!
# Integrals over compact Riemann surfaces

* `RiemannSurface.wedge`: the wedge product of two 1-forms with complex values,
  `(α ∧ β)(v, w) = α(v) β(w) - α(w) β(v)`.
* `RiemannSurface.integral`: **the integral of a 2-form** with complex values over a compact Riemann
  surface. There is no metric in the statements. `RiemannSurface.integral_eq` computes it with any
  continuous metric, and `RiemannSurface.integral_eq_setIntegral` in a chart, for forms that are
  zero outside of it, as `∫ η(∂x, ∂y) dx dy`.
* `RiemannSurface.integral_mextDeriv`: **Stokes' theorem**, `∫ dα = 0`.
* `RiemannSurface.IsHolomorphicOneForm.integral_wedge_dbar`: `∫ ∂̄f ∧ ω = 0` for a smooth function
  `f` and a holomorphic 1-form `ω`, since `∂̄f ∧ ω = d(f ω)`.
* `RiemannSurface.integral_wedge_conjForm_eq_neg`: **the sign in the comparison with the inner
  product**. For a Hermitian metric and 1-forms it is `∫ ⟨ω, *ψ⟩ = -∫ ω̄ ∧ ψ`.
* `RiemannSurface.integral_formInner_eq_integral_wedge`: **conformal invariance**. The inner product
  of 1-forms in `L²` is the same for all Hermitian metrics.
* `RiemannSurface.IsOneZero.eq_zero_of_integral_wedge`: `∫ ω̄ ∧ ω = 0` only for `ω = 0`, if `ω` is
  of type `(1,0)`. In fact `∫ ω̄ ∧ ω = i ∫ |ω|²`.
* `RiemannSurface.eq_zero_of_forall_integral_smul`: a continuous 2-form `η` with `∫ g η = 0` for all
  smooth functions `g` is zero.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### The wedge product of two 1-forms -/

section wedge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The wedge product of two 1-forms with complex values**:
`(α ∧ β)(v, w) = α(v) β(w) - α(w) β(v)`. -/
noncomputable def ContinuousAlternatingMap.wedgeOne (α β : V [⋀^Fin 1]→L[ℝ] ℂ) :
    V [⋀^Fin 2]→L[ℝ] ℂ :=
  oneWedge (Complex.reCLM ∘L (ofSubsingleton ℝ V ℂ (0 : Fin 1)).symm α) β +
    Complex.I • oneWedge (Complex.imCLM ∘L (ofSubsingleton ℝ V ℂ (0 : Fin 1)).symm α) β

theorem ContinuousAlternatingMap.wedgeOne_apply (α β : V [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 2 → V) :
    wedgeOne α β v = α ![v 0] * β ![v 1] - α ![v 1] * β ![v 0] := by
  have h1 : (Fin.removeNth 0 v : Fin 1 → V) = ![v 1] := funext (Fin.forall_fin_one.2 rfl)
  have h2 : (Fin.removeNth 1 v : Fin 1 → V) = ![v 0] := funext (Fin.forall_fin_one.2 rfl)
  have h3 (w : V) : (ofSubsingleton ℝ V ℂ (0 : Fin 1)).symm α w = α ![w] :=
    congrArg α (funext (Fin.forall_fin_one.2 rfl))
  have h4 (w : V) : α ![w] = ((α ![w]).re : ℂ) + Complex.I * ((α ![w]).im : ℂ) := by
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  rw [wedgeOne, _root_.add_apply, _root_.smul_apply, oneWedge_apply, oneWedge_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, h1, h2]
  simp only [ContinuousLinearMap.comp_apply, h3, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [h4 (v 0), h4 (v 1)]
  simp
  ring

end wedge

/-- `η = (*η) vol` for a form of the highest degree `k`, where `k` is equal to the dimension, but
not the same expression. -/
theorem apply_eq_volForm_smul {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {k d : ℕ}
    [Fact (finrank ℝ V = d)] (o : Orientation ℝ V (Fin d)) (h : 0 + k = d) (h' : d = k)
    (c : V [⋀^Fin k]→L[ℝ] F) (w : Fin k → V) :
    c w = volForm o (w ∘ Fin.cast h') • hodgeStar o h c 0 := by
  subst h'
  exact eq_volForm_smul o h c w

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- **The wedge product of two 1-forms on a Riemann surface**, with complex values. -/
noncomputable def wedge (α β : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M) :
    TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.wedgeOne (V := ℂ) (α x) (β x)

theorem wedge_apply (α β : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M)
    (v : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) x) :
    wedge α β x v = α x ![v 0] * β x ![v 1] - α x ![v 1] * β x ![v 0] :=
  ContinuousAlternatingMap.wedgeOne_apply (V := ℂ) (α x) (β x) v

section algebra

variable {α α' β β' : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}

theorem wedge_add_left : wedge (fun x => α x + α' x) β = fun x => wedge α β x + wedge α' β x := by
  funext x
  ext v
  simp only [wedge_apply, _root_.add_apply]
  ring

theorem wedge_add_right : wedge α (fun x => β x + β' x) = fun x => wedge α β x + wedge α β' x := by
  funext x
  ext v
  simp only [wedge_apply, _root_.add_apply]
  ring

theorem wedge_smul_left (c : ℂ) : wedge (fun x => c • α x) β = fun x => c • wedge α β x := by
  funext x
  ext v
  simp only [wedge_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem wedge_smul_right (c : ℂ) : wedge α (fun x => c • β x) = fun x => c • wedge α β x := by
  funext x
  ext v
  simp only [wedge_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The wedge product of two forms of class `C^k` is of class `C^k`. -/
theorem _root_.ContMDiffFormOn.wedge {k : WithTop ℕ∞} {U : Set M}
    (hα : ContMDiffFormOn 𝓘(ℝ, ℂ) k α U) (hβ : ContMDiffFormOn 𝓘(ℝ, ℂ) k β U) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) k (RiemannSurface.wedge α β) U := by
  intro e he
  let T : (ℂ [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] ℂ :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv : (ℂ [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] ℂ)
  let B (L : ℂ →L[ℝ] ℝ) : (ℂ [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ]
      ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.oneWedgeL ℂ ℂ 1 ∘L ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L ∘L T
  have h1 (L : ℂ →L[ℝ] ℝ) : ContDiffOn ℝ k (fun y => B L (formInChart 𝓘(ℝ, ℂ) e α y)
      (formInChart 𝓘(ℝ, ℂ) e β y)) (chartSet e U) :=
    ((B L).contDiff.comp_contDiffOn (hα e he)).clm_apply (hβ e he)
  refine ((h1 Complex.reCLM).add ((h1 Complex.imCLM).const_smul Complex.I)).congr fun y hy => ?_
  ext v
  have h2 (γ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (w : ℂ) :
      formInChart 𝓘(ℝ, ℂ) e γ y ![w] = γ (e.symm y) ![chartDerivSymm 𝓘(ℝ, ℂ) e y w] :=
    formInChart_apply_one γ y w
  refine Eq.trans ?_ (ContinuousAlternatingMap.wedgeOne_apply (formInChart 𝓘(ℝ, ℂ) e α y)
    (formInChart 𝓘(ℝ, ℂ) e β y) v).symm
  rw [h2, h2, h2, h2, formInChart_apply]
  exact wedge_apply α β _ _

end algebra

variable [IsManifold 𝓘(ℂ, ℂ) 1 M] {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} {f : M → ℂ}

omit [ChartedSpace ℂ M] [TopologicalSpace M] [IsManifold 𝓘(ℂ, ℂ) 1 M] in
private theorem wedge_aux {α β ω : (Fin 1 → ℂ) → ℂ} {a c : ℂ}
    (h : ∀ w : ℂ, α ![w] = β ![w] + w * a) (h' : ∀ w : ℂ, ω ![w] = w * c) (v w : ℂ) :
    α ![v] * ω ![w] - α ![w] * ω ![v] = β ![v] * ω ![w] - β ![w] * ω ![v] := by
  rw [h, h, h', h']
  ring

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **`α ∧ ω = 0` for two forms of type `(1,0)`.** More generally, `α ∧ ω` depends only on the
part of type `(0,1)` of `α`. -/
theorem wedge_eq_wedge_of_sub {α β : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hω : IsOneZero ω) (h : IsOneZero fun x => α x - β x) : wedge α ω = wedge β ω := by
  funext x
  ext v
  -- a form of type `(1,0)` is determined by its value on the vector `1`
  have h1 {γ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} (hγ : IsOneZero γ) :
      ∃ c : ℂ, ∀ w : ℂ, γ x ![w] = w * c := by
    let γ₀ : ℂ [⋀^Fin 1]→L[ℝ] ℂ := γ x
    refine ⟨γ₀ ![1], fun w => (oneForm_apply_eq γ₀ ![w]).trans ?_⟩
    have h3 : γ₀ ![Complex.I * 1] = Complex.I * γ₀ ![1] := hγ x (1 : ℂ)
    rw [mul_one] at h3
    rw [h3]
    simp only [Matrix.cons_val_fin_one, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im w]
    ring
  obtain ⟨a, ha⟩ := h1 h
  obtain ⟨c, hc⟩ := h1 hω
  have h2 (w : ℂ) : α x ![w] = β x ![w] + w * a := by
    rw [← ha]
    exact (add_sub_cancel _ _).symm
  rw [wedge_apply, wedge_apply]
  generalize v 0 = v₀
  generalize v 1 = v₁
  exact wedge_aux h2 hc v₀ v₁

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- `df ∧ ω = ∂̄f ∧ ω` for a form `ω` of type `(1,0)`. -/
theorem wedge_mvfderiv (hω : IsOneZero ω) (f : M → ℂ) :
    wedge (moneForm 𝓘(ℝ, ℂ) fun x => mvfderiv 𝓘(ℝ, ℂ) f x) ω = wedge (dbar f) ω := by
  refine wedge_eq_wedge_of_sub hω fun x v => ?_
  rw [_root_.sub_apply, _root_.sub_apply, dbar_apply, dbar_apply]
  simp only [moneForm_apply, Matrix.cons_val_fin_one, tangentI_tangentI, map_neg]
  linear_combination (1 / 2 * mvfderiv 𝓘(ℝ, ℂ) f x (tangentI x v)) * Complex.I_mul_I

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- The product of a form with a function with complex values. -/
theorem _root_.ContMDiffFormOn.smul_complex {n : ℕ} {k : WithTop ℕ∞} {U : Set M}
    {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] ℂ} (hω : ContMDiffFormOn 𝓘(ℝ, ℂ) k ω U)
    (hk : k ≤ ∞) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k f U) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) k (fun x => f x • ω x) U := by
  have h1 : (fun x => f x • ω x) =
      fun x => (f x).re • ω x + (f x).im • (Complex.I • ω x) := by
    funext x
    ext v
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (f x)]
    ring
  rw [h1]
  exact (hω.smul (Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn hf) hk).add
    ((hω.const_smul Complex.I).smul (Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn hf) hk)

private theorem mdifferentiableFormAt_smul {x : M} {χ : M → ℝ}
    (hχ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) χ x) (hω : MDifferentiableFormAt 𝓘(ℝ, ℂ) ω x) :
    MDifferentiableFormAt 𝓘(ℝ, ℂ) (fun x => χ x • ω x) x := by
  have hx := mem_interiorChartAt_source (I := 𝓘(ℝ, ℂ)) x
  have hg := isSmoothChart_interiorChartAt (I := 𝓘(ℝ, ℂ)) x
  have hy := (interiorChartAt 𝓘(ℝ, ℂ) x).map_source hx
  have hd : DifferentiableAt ℝ (χ ∘ (interiorChartAt 𝓘(ℝ, ℂ) x).symm)
      (interiorChartAt 𝓘(ℝ, ℂ) x x) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact MDifferentiableAt.comp _ (by rwa [(interiorChartAt 𝓘(ℝ, ℂ) x).left_inv hx])
      (hg.mdifferentiableAt_symm hy)
  exact hd.smul hω

/-- **The product rule** `d(f ω) = df ∧ ω + f dω`, for a function `f` with complex values and a
1-form `ω`. -/
theorem mextDeriv_smul_complex {x : M} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)
    (hω : MDifferentiableFormAt 𝓘(ℝ, ℂ) ω x) : mextDeriv 𝓘(ℝ, ℂ) (fun x => f x • ω x) x =
      wedge (moneForm 𝓘(ℝ, ℂ) fun x => mvfderiv 𝓘(ℝ, ℂ) f x) ω x +
        f x • mextDeriv 𝓘(ℝ, ℂ) ω x := by
  have h1 : (fun x => f x • ω x) =
      fun x => (f x).re • ω x + (f x).im • (Complex.I • ω x) := by
    funext x
    ext v
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (f x)]
    ring
  have h2 (L : ℂ →L[ℝ] ℝ) : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => L (f x)) x
      (L ∘L mvfderiv 𝓘(ℝ, ℂ) f x) := L.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt
  have h3 : mvfderiv 𝓘(ℝ, ℂ) (fun x => (f x).re) x = Complex.reCLM ∘L mvfderiv 𝓘(ℝ, ℂ) f x :=
    (h2 Complex.reCLM).mfderiv
  have h4 : mvfderiv 𝓘(ℝ, ℂ) (fun x => (f x).im) x = Complex.imCLM ∘L mvfderiv 𝓘(ℝ, ℂ) f x :=
    (h2 Complex.imCLM).mfderiv
  have h5 : MDifferentiableFormAt 𝓘(ℝ, ℂ) (fun x => Complex.I • ω x) x :=
    DifferentiableAt.const_smul hω Complex.I
  have h6 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => (f x).re) x :=
    (h2 Complex.reCLM).mdifferentiableAt
  have h7 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => (f x).im) x :=
    (h2 Complex.imCLM).mdifferentiableAt
  rw [h1, mextDeriv_add (mdifferentiableFormAt_smul h6 hω) (mdifferentiableFormAt_smul h7 h5),
    _root_.mextDeriv_smul h6 hω, _root_.mextDeriv_smul h7 h5, mextDeriv_const_smul, h3, h4,
    ContinuousAlternatingMap.oneWedge_smul]
  have h8 : wedge (moneForm 𝓘(ℝ, ℂ) fun x => mvfderiv 𝓘(ℝ, ℂ) f x) ω x =
      ContinuousAlternatingMap.oneWedge (Complex.reCLM ∘L mvfderiv 𝓘(ℝ, ℂ) f x) (ω x) +
        Complex.I • ContinuousAlternatingMap.oneWedge (Complex.imCLM ∘L mvfderiv 𝓘(ℝ, ℂ) f x)
          (ω x) := rfl
  rw [h8]
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im (f x)]
  ring

/-- **`d(f ω) = ∂̄f ∧ ω` for a holomorphic 1-form `ω`.** -/
theorem IsHolomorphicOneForm.mextDeriv_smul (hω : IsHolomorphicOneForm ω)
    (hf : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f) :
    mextDeriv 𝓘(ℝ, ℂ) (fun x => f x • ω x) = wedge (dbar f) ω := by
  obtain ⟨h1, h2, h3⟩ := isHolomorphicOneForm_iff.1 hω
  funext x
  rw [mextDeriv_smul_complex (hf x) (h1.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x)),
    h3, smul_zero, add_zero, wedge_mvfderiv h2]

variable [CompactSpace M] [T2Space M]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] [T2Space M] in
variable (M) in
/-- A compact Riemann surface has a countable basis of its topology. -/
theorem secondCountableTopology : SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ M

theorem zero_add_two : 0 + 2 = finrank ℝ ℂ := Complex.finrank_real_complex.symm

/-- **The integral of a 2-form over a compact Riemann surface**, for the orientation in which
`(v, i v)` is positive. In the definition a Hermitian metric is chosen, and `η` is written as
`(*η) vol`. By `integral_eq` the choice does not matter, and by `integral_eq_setIntegral` the
integral of a form that is zero outside a holomorphic chart is `∫ η(∂x, ∂y) dx dy`. -/
noncomputable def integral (η : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) : ℂ :=
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  haveI := secondCountableTopology M
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨(exists_isHermitianMetric M).choose⟩
  ∫ x, formStar (complexOrientation M).toFun zero_add_two η x 0 ∂riemannianVolume 𝓘(ℝ, ℂ) M

variable {η η' : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℂ}

/-- **The integral can be computed with every continuous metric.** -/
theorem integral_eq [hm : MeasurableSpace M] [hb : BorelSpace M] [SecondCountableTopology M]
    [g : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    [hg : IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    (η : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) :
    integral η = ∫ x, formStar (complexOrientation M).toFun zero_add_two η x 0
      ∂riemannianVolume 𝓘(ℝ, ℂ) M := by
  obtain rfl := hb.measurable_eq
  let : MeasurableSpace M := borel M
  have h := (exists_isHermitianMetric M).choose_spec
  exact integral_formStar_eq_of_metrics _ g.g
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨(exists_isHermitianMetric M).choose⟩; h.1.isContinuousRiemannianBundle) hg _ _ _

/-- **The integral in a holomorphic chart**: if `η` is zero outside the domain of the chart `e`,
then the integral is `∫ η(∂x, ∂y) dx dy` over the image of the chart, with the Lebesgue measure of
`ℂ`. -/
theorem integral_eq_setIntegral {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) (h : ∀ x ∉ e.source, η x = 0) :
    integral η = ∫ z in e.target, formInChart 𝓘(ℝ, ℂ) e η z ![1, Complex.I] := by
  obtain ⟨g, hg⟩ := exists_isHermitianMetric M
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
  have := hg.1.isContinuousRiemannianBundle
  have := secondCountableTopology M
  borelize M
  have hs := isSmoothChart he
  have h2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  let b : Basis (Fin (finrank ℝ ℂ)) ℝ ℂ := Complex.basisOneI.reindex (finCongr h2.symm)
  have hb : b.addHaar = volume := by
    rw [Basis.addHaar_reindex, ← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.addHaar_eq_volume
  rw [integral_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source) fun x hx => by
    rw [(formStar_eq_zero_iff _ x).2 (h x hx)]
    rfl, setIntegral_riemannianVolume_basis hs b, hb]
  refine setIntegral_congr_fun e.open_target.measurableSet fun z hz => ?_
  let v : TangentSpace 𝓘(ℝ, ℂ) (e.symm z) := chartDerivSymm 𝓘(ℝ, ℂ) e z 1
  have hv : v ≠ 0 := fun h3 => one_ne_zero ((hs.bijective_chartDerivSymm hz).1
    (h3.trans (map_zero (chartDerivSymm 𝓘(ℝ, ℂ) e z)).symm))
  have hI : chartDerivSymm 𝓘(ℝ, ℂ) e z Complex.I = tangentI _ v := by
    rw [← chartDerivSymm_I_mul he hz, mul_one]
  -- the coordinate vectors are a positive basis
  let w : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) (e.symm z) := ![v, tangentI _ v]
  have h3 : formInChart 𝓘(ℝ, ℂ) e η z ![1, Complex.I] = η (e.symm z) w := by
    rw [formInChart_apply]
    congr 1
    ext i
    fin_cases i
    · rfl
    · exact hI
  have h4 : 0 < volForm ((complexOrientation M).toFun (e.symm z)) (w ∘ Fin.cast h2) :=
    volForm_complexOrientation_pos hv _
  have h5 : (metricInChart 𝓘(ℝ, ℂ) e z).gramDensity b =
      volForm ((complexOrientation M).toFun (e.symm z)) (w ∘ Fin.cast h2) := by
    rw [gramDensity_metricInChart_eq_abs (complexOrientation M).toFun, ← abs_of_pos h4,
      formInChart_apply]
    congr 2
    ext i
    obtain ⟨j, rfl⟩ := (finCongr h2.symm).surjective i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    fin_cases j
    · simp [w, v]
    · simpa [w] using hI
  rw [h3, apply_eq_volForm_smul ((complexOrientation M).toFun (e.symm z)) zero_add_two h2, h5]
  rfl

/-! ### Linearity and Stokes' theorem -/

/-- Forms of the highest degree with continuous coefficients are integrable. -/
private theorem integrable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    (h : ContMDiffFormOn 𝓘(ℝ, ℂ) 0 η univ) :
    Integrable (fun x => formStar (complexOrientation M).toFun zero_add_two η x 0)
      (riemannianVolume 𝓘(ℝ, ℂ) M) := by
  have h1 := (h.memLpForm_of_compactSpace (μ := riemannianVolume 𝓘(ℝ, ℂ) M) 1).formStar
    (complexOrientation M).isOrientationOn (by simp) zero_add_two
  have h2 : formStar (complexOrientation M).toFun zero_add_two η = mzeroForm 𝓘(ℝ, ℂ)
      fun x => formStar (complexOrientation M).toFun zero_add_two η x 0 := by
    funext x
    ext v
    exact congrArg _ (Subsingleton.elim v 0)
  rw [h2] at h1
  exact memLp_one_iff_integrable.1 (memLpForm_mzeroForm_iff.1 h1)

theorem integral_add (h : ContMDiffFormOn 𝓘(ℝ, ℂ) 0 η univ)
    (h' : ContMDiffFormOn 𝓘(ℝ, ℂ) 0 η' univ) :
    integral (fun x => η x + η' x) = integral η + integral η' := by
  obtain ⟨g, hg⟩ := exists_isHermitianMetric M
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
  have := hg.1.isContinuousRiemannianBundle
  have := secondCountableTopology M
  borelize M
  rw [integral_eq, integral_eq, integral_eq, ← MeasureTheory.integral_add (integrable h)
    (integrable h')]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change hodgeStar _ _ (η x + η' x) 0 = hodgeStar _ _ (η x) 0 + hodgeStar _ _ (η' x) 0
  rw [hodgeStar_add]
  rfl

theorem integral_smul (c : ℂ) (η : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) :
    integral (fun x => c • η x) = c * integral η := by
  obtain ⟨g, hg⟩ := exists_isHermitianMetric M
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
  have := hg.1.isContinuousRiemannianBundle
  have := secondCountableTopology M
  borelize M
  rw [integral_eq, integral_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change hodgeStar _ _ (c • η x) 0 = c * hodgeStar _ _ (η x) 0
  rw [hodgeStar_smul]
  rfl

/-- The integral of a finite sum of 2-forms. -/
theorem integral_sum {κ : Type*} (s : Finset κ)
    {η : κ → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℂ}
    (h : ∀ k ∈ s, ContMDiffFormOn 𝓘(ℝ, ℂ) 0 (η k) univ) :
    integral (fun x => ∑ k ∈ s, η k x) = ∑ k ∈ s, integral (η k) := by
  classical
  suffices key : ContMDiffFormOn 𝓘(ℝ, ℂ) 0 (fun x => ∑ k ∈ s, η k x) univ ∧
      integral (fun x => ∑ k ∈ s, η k x) = ∑ k ∈ s, integral (η k) from key.2
  induction s using Finset.induction_on with
  | empty => exact ⟨.zero, by simpa using integral_smul (M := M) 0 fun _ => 0⟩
  | insert k s hk ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h k (Finset.mem_insert_self k s)
    simp only [Finset.sum_insert hk]
    exact ⟨h3.add h1, by rw [integral_add h3 h1, h2]⟩

/-- **Stokes' theorem**: `∫ dα = 0` for a 1-form of class `C^1` on a compact Riemann surface. -/
theorem integral_mextDeriv {α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : ContMDiffFormOn 𝓘(ℝ, ℂ) 1 α univ) : integral (mextDeriv 𝓘(ℝ, ℂ) α) = 0 := by
  obtain ⟨g, hg⟩ := exists_isHermitianMetric M
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
  have := hg.1.isContinuousRiemannianBundle
  have := secondCountableTopology M
  borelize M
  rw [integral_eq]
  exact hα.integral_formStar_mextDeriv_of_compactSpace (complexOrientation M).isOrientationOn _

/-- **`∫ ∂̄f ∧ ω = 0`** for a smooth function `f` and a holomorphic 1-form `ω` on a compact Riemann
surface. -/
theorem IsHolomorphicOneForm.integral_wedge_dbar (hω : IsHolomorphicOneForm ω)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) : integral (wedge (dbar f) ω) = 0 := by
  rw [← hω.mextDeriv_smul (hf.mdifferentiable (by simp))]
  exact integral_mextDeriv (((isHolomorphicOneForm_iff.1 hω).1.smul_complex le_rfl
    hf.contMDiffOn).of_le (by simp))

/-! ### The wedge product and the inner product -/

/-- **The sign.** For every Hermitian metric and 1-forms `ω`, `ψ` the pairing of
`Geomlib.Hodge.PoincareDuality` is `∫ ⟨ω, *ψ⟩ dvol = -∫ ω̄ ∧ ψ`. -/
theorem integral_wedge_conjForm_eq_neg [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    (hg : IsHermitianMetric M) (h : 1 + 1 = finrank ℝ ℂ)
    (ω ψ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) :
    ∫ x, formInner ℂ (ω x) (formStar (complexOrientation M).toFun h ψ x)
      ∂riemannianVolume 𝓘(ℝ, ℂ) M = -integral (wedge (conjForm ω) ψ) := by
  rw [integral_eq, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  -- an orthonormal basis `(v, i v)`
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace 𝓘(ℝ, ℂ) x, ‖v‖ = 1 := by
    have : Nontrivial (TangentSpace 𝓘(ℝ, ℂ) x) := inferInstanceAs (Nontrivial ℂ)
    exact exists_norm_eq _ zero_le_one
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_rotation (V := TangentSpace 𝓘(ℝ, ℂ) x) h2 (hg x)
    (tangentI_tangentI x) hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have h3 : volForm ((complexOrientation M).toFun x) (![v, tangentI x v] ∘ Fin.cast h2) = 1 := by
    have h4 := volForm_apply_sq ((complexOrientation M).toFun x) (b.reindex (finCongr h2.symm))
    have h5 : ⇑(b.reindex (finCongr h2.symm)) = ![v, tangentI x v] ∘ Fin.cast h2 := by
      rw [OrthonormalBasis.coe_reindex, hb]
      rfl
    have h6 := volForm_complexOrientation_pos hv0 h2
    rw [h5] at h4
    nlinarith
  have h7 := apply_eq_volForm_smul ((complexOrientation M).toFun x) zero_add_two h2
    (wedge (conjForm ω) ψ x) ![v, tangentI x v]
  rw [h3, one_smul, wedge_apply] at h7
  have h8 (w : TangentSpace 𝓘(ℝ, ℂ) x) :
      formStar (complexOrientation M).toFun h ψ x ![w] = -ψ x ![tangentI x w] := by
    rw [formStar_eq_neg_comp hg h]
    exact congrArg Neg.neg (congrArg (ψ x) (funext (Fin.forall_fin_one.2 rfl)))
  have h9 (w : TangentSpace 𝓘(ℝ, ℂ) x) : ψ x ![-w] = -ψ x ![w] := by
    have h10 := (ψ x).map_smul_univ (fun _ => (-1 : ℝ)) ![w]
    rw [Fin.prod_univ_one, neg_one_smul] at h10
    rw [← h10]
    exact congrArg (ψ x) (funext (Fin.forall_fin_one.2 (neg_one_smul ℝ w).symm))
  refine Eq.trans ?_ (congrArg Neg.neg h7)
  dsimp only
  rw [formInner_eq_of_norm_eq_one hg hv, h8, h8, tangentI_tangentI, h9]
  simp only [conjForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Conformal invariance**: the inner product of two 1-forms in `L²` is the same for all Hermitian
metrics. It is `∫ ω̄ ∧ *ψ`, where `(*ψ)(v) = -ψ(i v)`. -/
theorem integral_formInner_eq_integral_wedge [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    (hg : IsHermitianMetric M)
    (ω ψ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) :
    ∫ x, formInner ℂ (ω x) (ψ x) ∂riemannianVolume 𝓘(ℝ, ℂ) M =
      integral (wedge (conjForm ω) fun x => -(ψ x).compContinuousLinearMap (tangentI x)) := by
  have h : 1 + 1 = finrank ℝ ℂ := Complex.finrank_real_complex.symm
  have h1 := integral_wedge_conjForm_eq_neg hg h ω
    fun x => -(ψ x).compContinuousLinearMap (tangentI x)
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero, ← integral_neg] at h1
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 : formStar (complexOrientation M).toFun h
      (fun x => -(ψ x).compContinuousLinearMap (tangentI x)) x = (-1 : ℂ) • ψ x := by
    rw [formStar_eq_neg_comp hg]
    ext v
    have h3 := (ψ x).map_smul_univ (fun _ => (-1 : ℝ)) v
    rw [Fin.prod_univ_one, neg_one_smul] at h3
    have h4 : (fun i => tangentI x (tangentI x (v i))) = fun i => (-1 : ℝ) • v i :=
      funext fun i => (tangentI_tangentI x (v i)).trans (neg_one_smul ℝ (v i)).symm
    rw [_root_.smul_apply, neg_one_smul, ← h3, ← h4]
    exact neg_neg _
  dsimp only
  rw [h2, formInner_smul_right, neg_one_mul, neg_neg]

/-- **`∫ ω̄ ∧ ω = 0` only for `ω = 0`**, if `ω` is a continuous form of type `(1,0)`. -/
theorem IsOneZero.eq_zero_of_integral_wedge
    {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} (hω : IsOneZero ω)
    (hc : ContMDiffFormOn 𝓘(ℝ, ℂ) 0 ω univ)
    (h : integral (wedge (RiemannSurface.conjForm ω) ω) = 0) : ω = 0 := by
  obtain ⟨g, hg⟩ := exists_isHermitianMetric M
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
  obtain ⟨hg, hH⟩ := hg
  have := hg.isContinuousRiemannianBundle
  have := secondCountableTopology M
  borelize M
  have h2 : 1 + 1 = finrank ℝ ℂ := Complex.finrank_real_complex.symm
  have h3 (x : M) : formStar (complexOrientation M).toFun h2 ω x = -Complex.I • ω x := by
    rw [formStar_eq_neg_comp hH h2]
    ext v
    have h4 := hω x (v 0)
    have h5 : ω x v = ω x ![v 0] := congrArg (ω x) (funext (Fin.forall_fin_one.2 rfl))
    rw [_root_.smul_apply, h5, smul_eq_mul, neg_mul, ← h4]
    exact congrArg Neg.neg (congrArg (ω x) (funext (Fin.forall_fin_one.2 rfl)))
  have h4 := integral_wedge_conjForm_eq_neg hH h2 ω ω
  simp only [h3, formInner_smul_right, formInner_self, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at h4
  rw [h, neg_zero, integral_const_mul, mul_eq_zero, or_iff_right (by simp),
    integral_complex_ofReal, Complex.ofReal_eq_zero] at h4
  have h5 : Continuous fun x => formNorm (ω x) ^ 2 :=
    (continuousOn_univ.1 (hc.continuousOn_formNorm ℂ isOpen_univ)).pow 2
  funext x
  by_contra h6
  refine (h5.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
    (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) ?_).ne' h4
  exact pow_ne_zero 2 fun h7 => h6 (formNorm_eq_zero_iff.1 h7)

/-- **A continuous 2-form `η` with `∫ g η = 0` for all smooth functions `g` is zero.** -/
theorem eq_zero_of_forall_integral_smul (hη : ContMDiffFormOn 𝓘(ℝ, ℂ) 0 η univ)
    (h : ∀ g : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g → integral (fun x => (g x : ℂ) • η x) = 0) :
    η = 0 := by
  obtain ⟨g, hg⟩ := exists_isHermitianMetric M
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
  have := hg.1.isContinuousRiemannianBundle
  have := secondCountableTopology M
  borelize M
  have h1 := ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, ℂ)
    (integrable hη).locallyIntegrable fun g hg _ => by
      refine Eq.trans ?_ ((integral_eq _).symm.trans (h g hg))
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change g x • hodgeStar _ _ (η x) 0 = hodgeStar _ _ ((g x : ℂ) • η x) 0
      rw [hodgeStar_smul]
      exact Complex.real_smul
  have h2 : Continuous fun x => formNorm (η x) :=
    continuousOn_univ.1 (hη.continuousOn_formNorm ℂ isOpen_univ)
  have h3 : (fun x => formNorm (η x)) = fun _ => 0 :=
    (h2.ae_eq_iff_eq (riemannianVolume 𝓘(ℝ, ℂ) M) continuous_const).1 (h1.mono fun x hx => by
      rw [formNorm_eq_zero_iff, ← formStar_eq_zero_iff (o := (complexOrientation M).toFun)
        zero_add_two]
      ext v
      exact (congrArg _ (Subsingleton.elim v 0)).trans hx)
  exact funext fun x => formNorm_eq_zero_iff.1 (congrFun h3 x)

end RiemannSurface
