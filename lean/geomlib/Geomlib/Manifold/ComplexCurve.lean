/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.Coefficients
import Geomlib.Manifold.WeakFDeriv
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Geometry.Manifold.Complex

/-!
# Complex manifolds of dimension 1

A Riemann surface is here a type `M` with charts in `ℂ` and `[IsManifold 𝓘(ℂ, ℂ) 1 M]`, as in
Mathlib. By `RiemannSurface.isManifold_real`, an instance in the scope `RiemannSurface`, it is a
smooth manifold with the model `𝓘(ℝ, ℂ)`, and the differential forms of this library can be used.

* `RiemannSurface.tangentI`: the multiplication by `i` on the tangent spaces.
* `RiemannSurface.IsOneZero`, `RiemannSurface.IsZeroOne`: the 1-forms of type `(1,0)` and `(0,1)`,
  that is `g dz` and `g dz̄` in every holomorphic chart (`IsOneZero.formInChart_eq`,
  `IsZeroOne.formInChart_eq`; conversely `isOneZero_of_charts`, `isZeroOne_of_charts`).
* `RiemannSurface.dbar`: **the operator `∂̄` on functions**. In a chart it is `(∂f/∂z̄) dz̄`
  (`RiemannSurface.formInChart_dbar`). For `f` differentiable in the real sense, `∂̄f = 0` if and
  only if `f` is holomorphic in the sense of Mathlib (`RiemannSurface.dbar_eq_zero_iff`). Where `f`
  is not differentiable, `dbar f` is zero by convention, see
  `HodgeExamples.exists_dbar_eq_zero_not_mdifferentiableAt`.
* `RiemannSurface.IsHolomorphicOneForm`: **holomorphic 1-forms**, that is `g dz` with a holomorphic
  function `g` in every chart of the atlas. The same holds then in every holomorphic chart
  (`IsHolomorphicOneForm.exists_eq`), and on `ℂ` these are the forms `g dz` with an entire function
  `g` (`isHolomorphicOneForm_smul_dz_iff`).
* `RiemannSurface.isHolomorphicOneForm_iff`: **a 1-form is holomorphic if and only if it is smooth,
  of type `(1,0)` and closed.**
-/

open Set Filter Module Bundle
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {e : OpenPartialHomeomorph M ℂ}

namespace RiemannSurface

/-! ### The real structure -/

/-- A holomorphic change of coordinates is smooth in the real sense. -/
theorem contDiffGroupoid_le_real : contDiffGroupoid 1 𝓘(ℂ, ℂ) ≤ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
  have key {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
      (hf : ContDiffOn ℂ 1 (𝓘(ℂ, ℂ) ∘ f ∘ 𝓘(ℂ, ℂ).symm) (𝓘(ℂ, ℂ).symm ⁻¹' s ∩ range 𝓘(ℂ, ℂ))) :
      ContDiffOn ℝ ∞ (𝓘(ℝ, ℂ) ∘ f ∘ 𝓘(ℝ, ℂ).symm) (𝓘(ℝ, ℂ).symm ⁻¹' s ∩ range 𝓘(ℝ, ℂ)) := by
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ] at hf ⊢
    exact ((hf.differentiableOn one_ne_zero).contDiffOn hs).restrict_scalars ℝ
  refine StructureGroupoid.le_iff.2 fun e he => ?_
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he ⊢
  exact ⟨key e.open_source he.1, key e.open_target he.2⟩

theorem isManifold_real [IsManifold 𝓘(ℂ, ℂ) 1 M] : IsManifold 𝓘(ℝ, ℂ) ∞ M where
  compatible he he' := contDiffGroupoid_le_real (StructureGroupoid.compatible _ he he')

scoped[RiemannSurface] attribute [instance] RiemannSurface.isManifold_real

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

/-- A holomorphic chart is a smooth chart. -/
theorem isSmoothChart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) :
    IsSmoothChart 𝓘(ℝ, ℂ) e :=
  isSmoothChart_iff_mem_maximalAtlas.2 fun e' he' =>
    ⟨contDiffGroupoid_le_real (he e' he').1, contDiffGroupoid_le_real (he e' he').2⟩

theorem isSmoothChart_chartAt (x : M) : IsSmoothChart 𝓘(ℝ, ℂ) (chartAt ℂ x) :=
  isSmoothChart (IsManifold.chart_mem_maximalAtlas x)

/-- **Multiplication by `i`** on the tangent space at `x`. The tangent space is `ℂ` by the
definition of Mathlib, and the multiplication is that of `ℂ`. By `chartDerivSymm_I_mul` it does not
depend on the choice of the chart. -/
noncomputable def tangentI (x : M) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem tangentI_apply (x : M) (v : ℂ) : tangentI x v = (Complex.I * v : ℂ) := rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem tangentI_tangentI (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    tangentI x (tangentI x v) = -v := by
  have h (w : ℂ) : Complex.I * (Complex.I * w) = -w := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  exact h v

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- A complex derivative is a real derivative. -/
theorem _root_.HasMFDerivAt.restrictScalars_real {N N' : Type*} [TopologicalSpace N]
    [ChartedSpace ℂ N] [TopologicalSpace N'] [ChartedSpace ℂ N'] {f : N → N'} {x : N}
    {f' : ℂ →L[ℂ] ℂ} (h : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x f') :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (f'.restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
  ⟨h.1, h.2.restrictScalars ℝ⟩

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **The derivative of a holomorphic chart is complex linear.** -/
theorem chartDerivSymm_I_mul (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) {y : ℂ}
    (hy : y ∈ e.target) (v : ℂ) : chartDerivSymm 𝓘(ℝ, ℂ) e y (Complex.I * v) =
      tangentI _ (chartDerivSymm 𝓘(ℝ, ℂ) e y v) := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds hy)).mdifferentiableAt one_ne_zero
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm y
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm y (L.restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
    HasMFDerivAt.restrictScalars_real h1.hasMFDerivAt
  have h3 (w : ℂ) : chartDerivSymm 𝓘(ℝ, ℂ) e y w = L w :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => A w) h2.mfderiv
  rw [h3, h3, tangentI_apply]
  exact L.map_smul Complex.I v

/-! ### The types of 1-forms -/

/-- The form `dz` on `ℂ`, that is the identity of `ℂ`. -/
noncomputable def dz : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (.id ℝ ℂ)

/-- The form `dz̄` on `ℂ`, that is the complex conjugation. -/
noncomputable def dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp]
theorem dz_apply (v : Fin 1 → ℂ) : dz v = v 0 := rfl

@[simp]
theorem dzbar_apply (v : Fin 1 → ℂ) : dzbar v = starRingEnd ℂ (v 0) := rfl

/-- A 1-form on `ℂ` is determined by its values on the vectors `1` and `i`. -/
theorem oneForm_apply_eq (γ : ℂ [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 1 → ℂ) :
    γ v = (v 0).re • γ ![1] + (v 0).im • γ ![Complex.I] := by
  let L : ℂ →L[ℝ] ℂ := (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)).symm γ
  have h1 (w : ℂ) : γ ![w] = L w := congrArg γ (funext (Fin.forall_fin_one.2 rfl))
  have h2 : v = ![v 0] := funext (Fin.forall_fin_one.2 rfl)
  rw [h2, h1, h1, h1, ← map_smul, ← map_smul, ← map_add]
  congr 1
  simpa [mul_comm] using (Complex.re_add_im (v 0)).symm

/-- Two 1-forms on `ℂ` are equal if they are equal on real vectors and on imaginary vectors. -/
theorem oneForm_ext {α β : ℂ [⋀^Fin 1]→L[ℝ] ℂ} (h1 : α ![1] = β ![1])
    (hI : α ![Complex.I] = β ![Complex.I]) : α = β := by
  ext v
  rw [oneForm_apply_eq, oneForm_apply_eq β, h1, hI]

/-- **Forms of type `(1,0)`**: the 1-forms that are complex linear, `ω(i v) = i ω(v)`. In a
holomorphic chart they are the forms `g dz`. -/
def IsOneZero (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x), ω x ![tangentI x v] = Complex.I * ω x ![v]

/-- **Forms of type `(0,1)`**: the 1-forms that are conjugate linear, `ω(i v) = -i ω(v)`. In a
holomorphic chart they are the forms `g dz̄`. -/
def IsZeroOne (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x), ω x ![tangentI x v] = -Complex.I * ω x ![v]

variable {ω ω' : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} {f f' : M → ℂ}

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem formInChart_apply_one (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (y v : ℂ) :
    formInChart 𝓘(ℝ, ℂ) e ω y ![v] = ω (e.symm y) ![chartDerivSymm 𝓘(ℝ, ℂ) e y v] := by
  rw [formInChart_apply]
  congr 1
  ext i
  rw [Subsingleton.elim i 0]
  rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem formInChart_apply_I_mul (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M)
    (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) {y : ℂ} (hy : y ∈ e.target) (v : ℂ) :
    formInChart 𝓘(ℝ, ℂ) e ω y ![Complex.I * v] =
      ω (e.symm y) ![tangentI _ (chartDerivSymm 𝓘(ℝ, ℂ) e y v)] := by
  rw [formInChart_apply_one, chartDerivSymm_I_mul he hy]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **A form of type `(1,0)` is `g dz` in every holomorphic chart.** -/
theorem IsOneZero.formInChart_eq (hω : IsOneZero ω)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) {y : ℂ} (hy : y ∈ e.target) :
    formInChart 𝓘(ℝ, ℂ) e ω y = formInChart 𝓘(ℝ, ℂ) e ω y ![1] • dz := by
  refine oneForm_ext (by simp) ?_
  have h1 := formInChart_apply_I_mul he ω hy 1
  rw [hω, ← formInChart_apply_one, mul_one] at h1
  rw [h1, _root_.smul_apply, dz_apply, smul_eq_mul, mul_comm]
  rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **A form of type `(0,1)` is `g dz̄` in every holomorphic chart.** -/
theorem IsZeroOne.formInChart_eq (hω : IsZeroOne ω)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) {y : ℂ} (hy : y ∈ e.target) :
    formInChart 𝓘(ℝ, ℂ) e ω y = formInChart 𝓘(ℝ, ℂ) e ω y ![1] • dzbar := by
  refine oneForm_ext (by simp) ?_
  have h1 := formInChart_apply_I_mul he ω hy 1
  rw [hω, ← formInChart_apply_one, mul_one] at h1
  rw [h1, _root_.smul_apply, dzbar_apply, smul_eq_mul, mul_comm]
  simp

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- A vector at `x` in the chart `e`. -/
private theorem exists_chartDerivSymm_eq (he : IsSmoothChart 𝓘(ℝ, ℂ) e) {y : ℂ}
    (hy : y ∈ e.target) (v : TangentSpace 𝓘(ℝ, ℂ) (e.symm y)) :
    ∃ w : ℂ, chartDerivSymm 𝓘(ℝ, ℂ) e y w = v :=
  (he.bijective_chartDerivSymm hy).2 v

/-- **The type can be seen in charts**: if near every point `ω` is `g dz` in one holomorphic chart,
then it is of type `(1,0)`. -/
theorem isOneZero_of_charts (h : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M, x ∈ e.source ∧
    ∃ c : ℂ, formInChart 𝓘(ℝ, ℂ) e ω (e x) = c • dz) : IsOneZero ω := by
  intro x
  obtain ⟨e, he, hx, c, hc⟩ := h x
  have hy := e.map_source hx
  suffices ∀ v : TangentSpace 𝓘(ℝ, ℂ) (e.symm (e x)),
      ω (e.symm (e x)) ![tangentI _ v] = Complex.I * ω (e.symm (e x)) ![v] by
    rwa [e.left_inv hx] at this
  intro v
  obtain ⟨w, rfl⟩ := exists_chartDerivSymm_eq (isSmoothChart he) hy v
  rw [← formInChart_apply_I_mul he ω hy, ← formInChart_apply_one, hc]
  simp only [_root_.smul_apply, dz_apply, smul_eq_mul, Matrix.cons_val_fin_one]
  ring

/-- If near every point `ω` is `g dz̄` in one holomorphic chart, then it is of type `(0,1)`. -/
theorem isZeroOne_of_charts (h : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M, x ∈ e.source ∧
    ∃ c : ℂ, formInChart 𝓘(ℝ, ℂ) e ω (e x) = c • dzbar) : IsZeroOne ω := by
  intro x
  obtain ⟨e, he, hx, c, hc⟩ := h x
  have hy := e.map_source hx
  suffices ∀ v : TangentSpace 𝓘(ℝ, ℂ) (e.symm (e x)),
      ω (e.symm (e x)) ![tangentI _ v] = -Complex.I * ω (e.symm (e x)) ![v] by
    rwa [e.left_inv hx] at this
  intro v
  obtain ⟨w, rfl⟩ := exists_chartDerivSymm_eq (isSmoothChart he) hy v
  rw [← formInChart_apply_I_mul he ω hy, ← formInChart_apply_one, hc]
  simp only [_root_.smul_apply, dzbar_apply, smul_eq_mul, Matrix.cons_val_fin_one, map_mul,
    Complex.conj_I]
  ring

/-! ### The operator `∂̄` -/

/-- **The operator `∂̄` on functions**: `(∂̄f)(v) = (df(v) + i df(i v)) / 2`, the conjugate linear
part of `df`. In a holomorphic chart it is `(∂f/∂z̄) dz̄`, see `formInChart_dbar`. -/
noncomputable def dbar (f : M → ℂ) : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ :=
  moneForm 𝓘(ℝ, ℂ) fun x => (2⁻¹ : ℂ) • (mvfderiv 𝓘(ℝ, ℂ) f x +
    Complex.I • mvfderiv 𝓘(ℝ, ℂ) f x ∘L tangentI x)

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem dbar_apply (f : M → ℂ) (x : M) (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) :
    dbar f x v = 2⁻¹ * (mvfderiv 𝓘(ℝ, ℂ) f x (v 0) +
      Complex.I * mvfderiv 𝓘(ℝ, ℂ) f x (tangentI x (v 0))) := rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem isZeroOne_dbar (f : M → ℂ) : IsZeroOne (dbar f) := by
  intro x v
  rw [dbar_apply, dbar_apply]
  simp only [Matrix.cons_val_fin_one, tangentI_tangentI, map_neg]
  linear_combination (1 / 2 * mvfderiv 𝓘(ℝ, ℂ) f x (tangentI x v)) * Complex.I_mul_I

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **`∂̄` in a holomorphic chart**: `∂̄f = (∂f/∂z̄) dz̄` with `∂f/∂z̄ = (∂f/∂x + i ∂f/∂y) / 2`. -/
theorem formInChart_dbar (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M)
    (hs : IsSmoothChart 𝓘(ℝ, ℂ) e) (f : M → ℂ) {y : ℂ} (hy : y ∈ e.target) :
    formInChart 𝓘(ℝ, ℂ) e (dbar f) y = (2⁻¹ * (fderiv ℝ (f ∘ e.symm) y 1 +
      Complex.I * fderiv ℝ (f ∘ e.symm) y Complex.I)) • dzbar := by
  rw [(isZeroOne_dbar f).formInChart_eq he hy, formInChart_apply_one, dbar_apply,
    fderiv_comp_chart_symm hs f hy]
  congr 3
  have h1 := chartDerivSymm_I_mul he hy 1
  rw [mul_one] at h1
  rw [ContinuousLinearMap.comp_apply, h1]
  rfl

/-- **The Cauchy-Riemann equation**: a function that is differentiable in the real sense at `x` is
holomorphic there, that is differentiable in the complex sense, if and only if `∂̄f = 0` at `x`. -/
theorem dbar_eq_zero_iff {x : M} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :
    dbar f x = 0 ↔ MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := 1) x
  have hs := isSmoothChart_chartAt x
  have hx := mem_chart_source ℂ x
  have hy := (chartAt ℂ x).map_source hx
  rw [← formInChart_apply_chart_eq_zero hs hx, formInChart_dbar he hs f hy]
  have h1 : DifferentiableAt ℝ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    refine (mdifferentiableAt_iff_comp_chart_symm hs f hy).1 ?_
    rwa [(chartAt ℂ x).left_inv hx]
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x ↔
      DifferentiableAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    rw [mdifferentiableAt_iff, and_iff_right hf.continuousAt]
    simp [writtenInExtChartAt, Function.comp_def, differentiableWithinAt_univ]
  rw [h2, differentiableAt_complex_iff_differentiableAt_real, and_iff_right h1, smul_eq_mul]
  set a := fderiv ℝ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) 1
  set b := fderiv ℝ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) Complex.I
  constructor
  · intro h
    have h3 := DFunLike.congr_fun h ![1]
    simp only [_root_.smul_apply, dzbar_apply, Matrix.cons_val_fin_one, map_one, smul_eq_mul,
      mul_one, _root_.zero_apply] at h3
    linear_combination (-2 * Complex.I) * h3 + b * Complex.I_mul_I
  · intro h
    rw [h, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, mul_zero, zero_smul]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem dbar_const (c : ℂ) (x : M) : dbar (fun _ : M => c) x = 0 := by
  ext v
  rw [dbar_apply]
  simp [mvfderiv]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- `∂̄f` at `x` depends on `f` near `x` only. -/
theorem dbar_congr {x : M} (h : f =ᶠ[𝓝 x] f') : dbar f x = dbar f' x := by
  have h1 : mvfderiv 𝓘(ℝ, ℂ) f x = mvfderiv 𝓘(ℝ, ℂ) f' x := h.mfderiv_eq
  ext v
  rw [dbar_apply, dbar_apply, h1]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem dbar_add {x : M} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)
    (hf' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' x) :
    dbar (fun x => f x + f' x) x = dbar f x + dbar f' x := by
  have h1 : mvfderiv 𝓘(ℝ, ℂ) (fun x => f x + f' x) x =
      mvfderiv 𝓘(ℝ, ℂ) f x + mvfderiv 𝓘(ℝ, ℂ) f' x := mvfderiv_add hf hf'
  ext v
  rw [_root_.add_apply, dbar_apply, dbar_apply, dbar_apply, h1]
  simp only [_root_.add_apply]
  ring

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **The rule of Leibniz** for `∂̄`. -/
theorem dbar_mul {x : M} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)
    (hf' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' x) :
    dbar (fun x => f x * f' x) x = f x • dbar f' x + f' x • dbar f x := by
  have h1 (v : TangentSpace 𝓘(ℝ, ℂ) x) : mvfderiv 𝓘(ℝ, ℂ) (fun x => f x * f' x) x v =
      f x * mvfderiv 𝓘(ℝ, ℂ) f' x v + f' x * mvfderiv 𝓘(ℝ, ℂ) f x v :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (hf.hasMFDerivAt.mul hf'.hasMFDerivAt).mfderiv
  ext v
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, dbar_apply, dbar_apply, dbar_apply,
    h1, h1, smul_eq_mul, smul_eq_mul]
  ring

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- A form is of class `C^k` near `x` in the chart `e` if it is `g α` there, with a constant form
`α` and a function `g` of class `C^k`. -/
private theorem contDiffAt_formInChart_of_eq {k : WithTop ℕ∞} {α : ℂ [⋀^Fin 1]→L[ℝ] ℂ} {g : ℂ → ℂ}
    {y : ℂ} (hy : y ∈ e.target) (hg : ContDiffAt ℝ k g y)
    (h : ∀ z ∈ e.target, formInChart 𝓘(ℝ, ℂ) e ω z = g z • α) :
    ContDiffAt ℝ k (formInChart 𝓘(ℝ, ℂ) e ω) y :=
  (hg.smul contDiffAt_const).congr_of_eventuallyEq
    (eventually_of_mem (e.open_target.mem_nhds hy) h)

/-- **`∂̄f` is smooth** if `f` is smooth. -/
theorem contMDiffFormOn_dbar (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (dbar f) univ := by
  refine .of_charts le_rfl fun x _ => ⟨chartAt ℂ x, isSmoothChart_chartAt x,
    mem_chart_source ℂ x, ?_⟩
  have hs := isSmoothChart_chartAt x
  have hy := (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  refine contDiffAt_formInChart_of_eq hy ?_ fun z hz => formInChart_dbar
    (IsManifold.chart_mem_maximalAtlas x) hs f hz
  have h1 : ContDiffAt ℝ ∞ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    (hf.contMDiffOn.comp (t := univ) hs.contMDiffOn_symm fun _ _ =>
      mem_univ _).contDiffOn.contDiffAt ((chartAt ℂ x).open_target.mem_nhds hy)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) :=
    h1.fderiv_right (by simp)
  exact contDiffAt_const.mul ((h2.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (h2.clm_apply contDiffAt_const)))

/-- The form `v ↦ ω(i v)` is as smooth as `ω`. -/
theorem _root_.ContMDiffFormOn.comp_tangentI {k : WithTop ℕ∞}
    (h : ContMDiffFormOn 𝓘(ℝ, ℂ) k ω univ) (hk : k ≤ ∞) : ContMDiffFormOn 𝓘(ℝ, ℂ) k
      (fun x => (ω x).compContinuousLinearMap (tangentI x)) univ := by
  refine .of_charts hk fun x _ => ⟨chartAt ℂ x, isSmoothChart_chartAt x,
    mem_chart_source ℂ x, ?_⟩
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := 1) x
  have hy := (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  have h1 := h _ (isSmoothChart_chartAt x)
  rw [chartSet_univ] at h1
  let J : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  refine (((ContinuousAlternatingMap.compContinuousLinearMapCLM J).contDiff.contDiffAt.comp _
    (h1.contDiffAt ((chartAt ℂ x).open_target.mem_nhds hy)))).congr_of_eventuallyEq
      (eventually_of_mem ((chartAt ℂ x).open_target.mem_nhds hy) fun z hz => ?_)
  ext v
  exact congrArg (ω _) (funext fun i => (chartDerivSymm_I_mul he hz (v i)).symm)

/-! ### Complex conjugation -/

/-- The complex conjugate of a form. -/
noncomputable def conjForm {n : ℕ} (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] ℂ) (x : M) :
    TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (ω x)

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
@[simp]
theorem conjForm_apply {n : ℕ} (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] ℂ) (x : M)
    (v : Fin n → TangentSpace 𝓘(ℝ, ℂ) x) : conjForm ω x v = starRingEnd ℂ (ω x v) := rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
@[simp]
theorem conjForm_conjForm {n : ℕ} (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] ℂ) :
    conjForm (conjForm ω) = ω := by
  funext x
  ext v
  simp

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **The conjugate of a form of type `(1,0)` is of type `(0,1)`.** -/
theorem IsOneZero.conjForm (hω : IsOneZero ω) : IsZeroOne (conjForm ω) := fun x v => by
  rw [conjForm_apply, conjForm_apply, hω, map_mul, Complex.conj_I]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- The conjugate of a form of type `(0,1)` is of type `(1,0)`. -/
theorem IsZeroOne.conjForm (hω : IsZeroOne ω) : IsOneZero (conjForm ω) := fun x v => by
  rw [conjForm_apply, conjForm_apply, hω, map_mul, map_neg, Complex.conj_I, neg_neg]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem _root_.ContMDiffFormOn.conjForm {n : ℕ} {k : WithTop ℕ∞} {U : Set M}
    {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] ℂ} (h : ContMDiffFormOn 𝓘(ℝ, ℂ) k ω U) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) k (conjForm ω) U := h.clm_comp _

theorem mextDeriv_conjForm {n : ℕ} {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] ℂ} {x : M}
    (h : MDifferentiableFormAt 𝓘(ℝ, ℂ) ω x) :
    mextDeriv 𝓘(ℝ, ℂ) (conjForm ω) x = conjForm (mextDeriv 𝓘(ℝ, ℂ) ω) x :=
  mextDeriv_clm_comp h _

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- `d(f̄)` is the conjugate of `df`. -/
theorem moneForm_mvfderiv_conj {x : M} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :
    moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) fun x => starRingEnd ℂ (f x)) x =
      conjForm (moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) f)) x := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x => starRingEnd ℂ (f x)) x
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L mvfderiv 𝓘(ℝ, ℂ) f x) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt
  ext v
  exact congrArg (fun A : ℂ →L[ℝ] ℂ => A (v 0)) h1.mfderiv

/-! ### Holomorphic 1-forms -/

/-- **Holomorphic 1-forms**: in every chart of the atlas `ω` is `g dz` with a holomorphic function
`g`. By `IsHolomorphicOneForm.exists_eq` this holds then in every holomorphic chart, and by
`isHolomorphicOneForm_iff` the holomorphic 1-forms are the smooth closed forms of type `(1,0)`. -/
def IsHolomorphicOneForm (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) : Prop :=
  ∀ e ∈ atlas ℂ M, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g e.target ∧
    ∀ z ∈ e.target, formInChart 𝓘(ℝ, ℂ) e ω z = g z • dz

/-- `d(g α) (v, w) = dg(v) α(w) - dg(w) α(v)` for a constant 1-form `α` on `ℂ`. -/
theorem extDeriv_smul_const_apply {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (α : ℂ [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 2 → ℂ) : extDeriv (fun z => g z • α) z v =
      fderiv ℝ g z (v 0) * α ![v 1] - fderiv ℝ g z (v 1) * α ![v 0] := by
  have h1 : fderiv ℝ (fun z => g z • α) z = (fderiv ℝ g z).smulRight α :=
    (hg.hasFDerivAt.smul_const α).fderiv
  have h2 : (Fin.removeNth 0 v : Fin 1 → ℂ) = ![v 1] := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  have h3 : (Fin.removeNth 1 v : Fin 1 → ℂ) = ![v 0] := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [extDeriv, h1, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, h2, h3]
  simp [sub_eq_add_neg]

/-- **The form `g dz` is closed at `z` if and only if `g` is holomorphic at `z`.** -/
theorem extDeriv_smul_dz_eq_zero_iff {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    extDeriv (fun z => g z • dz) z = 0 ↔ DifferentiableAt ℂ g z := by
  constructor
  · intro h
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hg, ?_⟩
    have h1 := (extDeriv_smul_const_apply hg dz ![1, Complex.I]).symm.trans
      (DFunLike.congr_fun h _)
    simp only [dz_apply, Matrix.cons_val_zero, Matrix.cons_val_one, _root_.zero_apply] at h1
    rw [smul_eq_mul]
    linear_combination -h1
  · intro h
    ext v
    have h1 (w : ℂ) : fderiv ℝ g z w = fderiv ℂ g z 1 * w := by
      rw [h.fderiv_restrictScalars ℝ]
      change fderiv ℂ g z w = _
      conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
    rw [extDeriv_smul_const_apply hg, h1, h1]
    simp only [dz_apply, Matrix.cons_val_fin_one, _root_.zero_apply]
    ring

/-- A smooth closed form of type `(1,0)` is `g dz` with a holomorphic function `g`. -/
private theorem exists_eq_of_closed (h1 : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ ω univ) (h2 : IsOneZero ω)
    (h3 : ∀ x, mextDeriv 𝓘(ℝ, ℂ) ω x = 0) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g e.target ∧
      ∀ z ∈ e.target, formInChart 𝓘(ℝ, ℂ) e ω z = g z • dz := by
  have hs := isSmoothChart he
  refine ⟨fun z => formInChart 𝓘(ℝ, ℂ) e ω z ![1], fun z hz => ?_, fun z hz =>
    h2.formInChart_eq he hz⟩
  have h4 : DifferentiableAt ℝ (formInChart 𝓘(ℝ, ℂ) e ω) z := by
    have h5 := h1 e hs
    rw [chartSet_univ] at h5
    exact (h5.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have h5 : DifferentiableAt ℝ (fun z => formInChart 𝓘(ℝ, ℂ) e ω z ![1]) z :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℂ ![(1 : ℂ)]).differentiableAt.comp z h4
  refine ((extDeriv_smul_dz_eq_zero_iff h5).1 ?_).differentiableWithinAt
  have h6 : (fun z => formInChart 𝓘(ℝ, ℂ) e ω z ![1] • dz) =ᶠ[𝓝 z] formInChart 𝓘(ℝ, ℂ) e ω :=
    eventually_of_mem (e.open_target.mem_nhds hz) fun w hw => (h2.formInChart_eq he hw).symm
  rw [h6.extDeriv_eq, ← formInChart_mextDeriv hs ω hz, formInChart_eq_zero_iff hs hz]
  exact h3 _

/-- **The holomorphic 1-forms are the smooth closed forms of type `(1,0)`.** -/
theorem isHolomorphicOneForm_iff : IsHolomorphicOneForm ω ↔
    ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ ω univ ∧ IsOneZero ω ∧ ∀ x, mextDeriv 𝓘(ℝ, ℂ) ω x = 0 := by
  constructor
  · intro h
    refine ⟨.of_charts le_rfl fun x _ => ?_, isOneZero_of_charts fun x => ?_, fun x => ?_⟩ <;>
      obtain ⟨g, hg, hω⟩ := h _ (chart_mem_atlas ℂ x) <;>
      have hx := mem_chart_source ℂ x <;>
      have hs := isSmoothChart_chartAt x <;>
      have hy := (chartAt ℂ x).map_source hx <;>
      have ho := (chartAt ℂ x).open_target
    · exact ⟨_, hs, hx, contDiffAt_formInChart_of_eq hy (((hg.contDiffOn ho).restrict_scalars
        ℝ).contDiffAt (ho.mem_nhds hy)) hω⟩
    · exact ⟨_, IsManifold.chart_mem_maximalAtlas x, hx, _, hω _ hy⟩
    · have h1 := hg.differentiableAt (ho.mem_nhds hy)
      have h2 : formInChart 𝓘(ℝ, ℂ) (chartAt ℂ x) ω =ᶠ[𝓝 (chartAt ℂ x x)] fun z => g z • dz :=
        eventually_of_mem (ho.mem_nhds hy) hω
      rw [← formInChart_apply_chart_eq_zero hs hx, formInChart_mextDeriv hs ω hy, h2.extDeriv_eq]
      exact (extDeriv_smul_dz_eq_zero_iff (h1.restrictScalars ℝ)).2 h1
  · rintro ⟨h1, h2, h3⟩ e he
    exact exists_eq_of_closed h1 h2 h3 (IsManifold.subset_maximalAtlas he)

/-- **A holomorphic 1-form is `g dz` in every holomorphic chart**, with a holomorphic function
`g`. -/
theorem IsHolomorphicOneForm.exists_eq (h : IsHolomorphicOneForm ω)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g e.target ∧
      ∀ z ∈ e.target, formInChart 𝓘(ℝ, ℂ) e ω z = g z • dz :=
  have ⟨h1, h2, h3⟩ := isHolomorphicOneForm_iff.1 h
  exists_eq_of_closed h1 h2 h3 he

/-- **On `ℂ` the holomorphic 1-forms are the forms `g dz`** with entire functions `g`. -/
theorem isHolomorphicOneForm_smul_dz_iff {g : ℂ → ℂ} :
    IsHolomorphicOneForm (M := ℂ) (fun z => g z • dz) ↔ Differentiable ℂ g := by
  constructor
  · intro h
    obtain ⟨g', hg', h1⟩ := h _ (chartedSpaceSelf_atlas.2 rfl)
    rw [← differentiableOn_univ]
    refine hg'.congr fun z hz => ?_
    have h2 := h1 z hz
    rw [formInChart_refl] at h2
    simpa using DFunLike.congr_fun h2 ![1]
  · intro hg e he
    obtain rfl := chartedSpaceSelf_atlas.1 he
    exact ⟨g, hg.differentiableOn, fun z _ => by rw [formInChart_refl]⟩

end RiemannSurface
