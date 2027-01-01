/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.OrthonormalTrace
import Geomlib.Manifold.Riemannian.Gradient
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace

/-!
# The divergence of a vector field in a chart

The divergence of a vector field `X` is the trace of `v ↦ ∇_v X` for the Levi-Civita connection. In
a chart with the density `ρ = √det g` and the expression `ξ` of `X` it is `ρ⁻¹ ∑ ∂ᵢ (ρ ξⁱ)`.

## Main definitions

* `divAt I X x`: the divergence `∑ ⟪∇_{eᵢ} X, eᵢ⟫` for an orthonormal basis `eᵢ`.

## Main statements

* `ContinuousLinearMap.fderiv_gramDensity`: the derivative of `√det g`.
* `IsSmoothChart.fieldInChart_mlieBracket`: the Lie bracket in a chart.
* `IsSmoothChart.inner_leviCivitaConnection_self`: the diagonal entries of `∇X` in a chart.
* `IsSmoothChart.trace_fderiv_smul_fieldInChart`: the formula `∑ ∂ᵢ (ρ ξⁱ) = ρ div X`.
-/

open Set Filter Module Bundle VectorField
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

/-! ### The derivative of the determinant and of the density -/

section density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The derivative of the determinant at the identity matrix is the trace. -/
theorem Matrix.fderiv_det_of_eq_one {A : E → Matrix ι ι ℝ} {y : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) y) (h1 : A y = 1) :
    DifferentiableAt ℝ (fun z => (A z).det) y ∧
      ∀ v, fderiv ℝ (fun z => (A z).det) y v = ∑ i, fderiv ℝ (fun z => A z i i) y v := by
  let f : (ι → ι → ℝ) → ℝ := fun a => (Matrix.of a).det
  let a : E → ι → ι → ℝ := fun z i j => A z i j
  have hf : Differentiable ℝ f := by
    have : ContDiff ℝ 1 f := by
      simp only [f, Matrix.det_apply, Matrix.of_apply]
      exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => by fun_prop).const_smul _
    exact this.differentiable one_ne_zero
  have ha : HasFDerivAt a (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
      fderiv ℝ (fun z => A z i j) y) y :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (hA i j).hasFDerivAt
  have h2 := (hf (a y)).hasFDerivAt.comp y ha
  -- the derivative of `det` on a line through the identity matrix
  have h3 : ∀ m : ι → ι → ℝ, fderiv ℝ f (a y) m = ∑ i, m i i := by
    intro m
    have h4 : HasDerivAt (fun t : ℝ => f (a y + t • m)) (fderiv ℝ f (a y) m) 0 := by
      have h5 : HasDerivAt (fun t : ℝ => a y + t • m) m 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add (a y)
      have h6 := (hf (a y + (0 : ℝ) • m)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h5
      rwa [zero_smul, add_zero] at h6
    set p := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
      (Matrix.of m).map Polynomial.C)).divX.divX
    have h7 : (fun t : ℝ => f (a y + t • m)) =
        fun t => 1 + (Matrix.of m).trace * t + p.eval t * t ^ 2 := by
      funext t
      rw [← Matrix.det_one_add_smul t (Matrix.of m), ← h1]
      rfl
    have h8 : HasDerivAt (fun t : ℝ => 1 + (Matrix.of m).trace * t + p.eval t * t ^ 2)
        (Matrix.of m).trace 0 := by
      have h9 := (((hasDerivAt_id (0 : ℝ)).const_mul (Matrix.of m).trace).const_add 1).add
        ((p.hasDerivAt 0).mul ((hasDerivAt_id (0 : ℝ)).pow 2))
      refine HasDerivAt.congr_deriv (f := fun t : ℝ => 1 + (Matrix.of m).trace * t +
        p.eval t * t ^ 2) h9 ?_
      simp
    rw [h7] at h4
    exact h4.unique h8
  exact ⟨h2.differentiableAt, fun v => (congrArg (fun L : E →L[ℝ] ℝ => L v) h2.fderiv).trans
    (h3 _)⟩

/-- **The derivative of the density `√det g`** at the point `y` is the density times half the trace
of the derivative of `g`, taken with a basis `c` that is orthonormal for `g y`. -/
theorem ContinuousLinearMap.fderiv_gramDensity {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}
    (hg : DifferentiableAt ℝ g y) (b c : Basis ι ℝ E)
    (hc : ∀ i j, g y (c i) (c j) = if i = j then 1 else 0) :
    DifferentiableAt ℝ (fun z => (g z).gramDensity b) y ∧
      ∀ v, fderiv ℝ (fun z => (g z).gramDensity b) y v = (g y).gramDensity b *
        (2⁻¹ * ∑ i, fderiv ℝ (fun z => g z (c i) (c i)) y v) := by
  have := c.finiteDimensional_of_finite
  let T : E →L[ℝ] E := (c.equiv b (Equiv.refl ι)).toLinearMap.toContinuousLinearMap
  have hT : (fun i => T (c i)) = b := by
    funext i
    exact c.equiv_apply i b (Equiv.refl ι)
  have h1 : ∀ z, (g z).gramDensity b = |T.det| * (g z).gramDensity c := fun z => by
    rw [← ContinuousLinearMap.gramDensity_comp, hT]
  let A : E → Matrix ι ι ℝ := fun z => Matrix.of fun i j => g z (c i) (c j)
  have hA : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) y := fun i j =>
    (hg.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hA1 : A y = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hc i j
  obtain ⟨h2, h3⟩ := Matrix.fderiv_det_of_eq_one hA hA1
  have h3' : ∀ v, fderiv ℝ (fun z => (A z).det) y v =
    ∑ i, fderiv ℝ (fun z => g z (c i) (c i)) y v := h3
  have h4 : (A y).det = 1 := by rw [hA1, Matrix.det_one]
  have h5 : HasFDerivAt (fun z => (g z).gramDensity c)
      ((1 / (2 * √(A y).det)) • fderiv ℝ (fun z => (A z).det) y) y :=
    h2.hasFDerivAt.sqrt (by rw [h4]; exact one_ne_zero)
  have h6 : (g y).gramDensity c = 1 := (congrArg Real.sqrt h4).trans Real.sqrt_one
  have h7 := h5.const_mul |T.det|
  simp only [h1]
  refine ⟨h7.differentiableAt, fun v => ?_⟩
  rw [h7.fderiv, h6, h4, Real.sqrt_one, mul_one, _root_.smul_apply, _root_.smul_apply, h3' v,
    smul_eq_mul, smul_eq_mul]
  ring

end density

/-! ### Vector fields in a chart -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : OpenPartialHomeomorph M E} {y : E}

/-- On a vector space the Lie bracket of a manifold is the Lie bracket. -/
private theorem mlieBracket_model (V W : ∀ x : E, TangentSpace 𝓘(ℝ, E) x) :
    mlieBracket 𝓘(ℝ, E) V W = lieBracket ℝ V W := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact lieBracketWithin_univ

namespace IsSmoothChart

/-- The derivative of the inverse chart is the inverse of the derivative of the chart. -/
theorem chartDerivSymm_mfderiv (he : IsSmoothChart I e) (hy : y ∈ e.target)
    (v : TangentSpace I (e.symm y)) :
    chartDerivSymm I e y (mfderiv I 𝓘(ℝ, E) e (e.symm y) v) = v := by
  have h := (he.mfderivEquiv (e.map_target hy)).symm_apply_apply v
  rw [he.mfderivEquiv_symm_apply, e.right_inv hy] at h
  exact h

theorem mfderiv_chartDerivSymm (he : IsSmoothChart I e) (hy : y ∈ e.target) (u : E) :
    (mfderiv I 𝓘(ℝ, E) e (e.symm y) (chartDerivSymm I e y u) : E) = u :=
  (he.bijective_chartDerivSymm hy).1 (he.chartDerivSymm_mfderiv hy _)

/-- The expression of a vector field in a chart is its pullback under the inverse chart. -/
theorem fieldInChart_eq_mpullback (he : IsSmoothChart I e) (X : ∀ x : M, TangentSpace I x)
    (hy : y ∈ e.target) :
    fieldInChart I e X y = mpullback 𝓘(ℝ, E) I e.symm X y := by
  have h : (chartDerivSymm I e y).inverse =
      (mfderiv I 𝓘(ℝ, E) e (e.symm y) : TangentSpace I (e.symm y) →L[ℝ] E) :=
    ContinuousLinearMap.inverse_eq
      (ContinuousLinearMap.ext fun v => he.chartDerivSymm_mfderiv hy v)
      (ContinuousLinearMap.ext fun v => he.mfderiv_chartDerivSymm hy v)
  exact (congrArg (fun L : TangentSpace I (e.symm y) →L[ℝ] E => L (X (e.symm y))) h).symm

variable [CompleteSpace E] [IsManifold I ∞ M]

/-- **The Lie bracket in a chart.** -/
theorem fieldInChart_mlieBracket (he : IsSmoothChart I e) {X Y : ∀ x : M, TangentSpace I x}
    (hy : y ∈ e.target)
    (hX : MDifferentiableAt I I.tangent (fun x => (⟨x, X x⟩ : TangentBundle I M)) (e.symm y))
    (hY : MDifferentiableAt I I.tangent (fun x => (⟨x, Y x⟩ : TangentBundle I M)) (e.symm y)) :
    fieldInChart I e (mlieBracket I X Y) y =
      lieBracket ℝ (fieldInChart I e X) (fieldInChart I e Y) y := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm y :=
    he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hy)
  have h2 : ∀ Z : ∀ x : M, TangentSpace I x,
      mpullback 𝓘(ℝ, E) I e.symm Z =ᶠ[𝓝 y] fieldInChart I e Z := fun Z => by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (he.fieldInChart_eq_mpullback Z hz).symm
  rw [he.fieldInChart_eq_mpullback _ hy, mpullback_mlieBracket hX hY h1
    (by rw [minSmoothness_of_isRCLikeNormedField]; simp)]
  exact ((h2 X).mlieBracket_vectorField_eq (h2 Y)).trans (congrFun (mlieBracket_model _ _) y)

omit [CompleteSpace E] in
/-- The coordinate vector field of the constant vector `u`, and `0` outside of the chart: its
expression in the chart is `u`, and it is differentiable. -/
private theorem exists_coordField (he : IsSmoothChart I e) (u : E) :
    ∃ U : ∀ x : M, TangentSpace I x, (∀ y ∈ e.target, U (e.symm y) = chartDerivSymm I e y u) ∧
      (∀ y ∈ e.target, fieldInChart I e U y = u) ∧
      ∀ x ∈ e.source, MDifferentiableAt I I.tangent (fun x => (⟨x, U x⟩ : TangentBundle I M))
        x := by
  classical
  let U : ∀ x : M, TangentSpace I x := fun x =>
    if hx : x ∈ e.source then (he.mfderivEquiv hx).symm u else 0
  have h1 : ∀ y ∈ e.target, fieldInChart I e U y = u := fun y hy => by
    have h2 : U (e.symm y) = (he.mfderivEquiv (e.map_target hy)).symm u :=
      dite_eq_left (e.map_target hy)
    rw [fieldInChart, h2]
    exact (he.mfderivEquiv (e.map_target hy)).apply_symm_apply u
  refine ⟨U, fun y hy => ?_, h1, fun x hx => ?_⟩
  · rw [← he.chartDerivSymm_fieldInChart U hy, h1 y hy]
  · have h3 : ContDiffOn ℝ 1 (fieldInChart I e U) e.target :=
      (contDiffOn_const (c := u)).congr h1
    exact ((he.contMDiffOn_of_fieldInChart h3 (by simp)).contMDiffAt
      (e.open_source.mem_nhds hx)).mdifferentiableAt one_ne_zero

end IsSmoothChart

/-! ### The Levi-Civita connection and the divergence -/

section riemannian

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

open CovariantDerivative

/-- **The diagonal entries of `∇X` in a chart**: `⟪∇_u X, u⟫ = ½ (D_ξ g)(u, u) + g(D_u ξ, u)` for
the coordinate vector field `u` and the expression `ξ` of `X`. -/
theorem IsSmoothChart.inner_leviCivitaConnection_self (he : IsSmoothChart I e) (hy : y ∈ e.target)
    {X : ∀ x : M, TangentSpace I x}
    (hX : MDifferentiableAt I I.tangent (fun x => (⟨x, X x⟩ : TangentBundle I M)) (e.symm y))
    (u : E) :
    inner ℝ (leviCivitaConnection I M X (e.symm y) (chartDerivSymm I e y u))
      (chartDerivSymm I e y u) =
      2⁻¹ * fderiv ℝ (fun z => metricInChart I e z u u) y (fieldInChart I e X y) +
        metricInChart I e y (fderiv ℝ (fieldInChart I e X) y u) u := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨U, hU, hUc, hUd⟩ := he.exists_coordField u
  have hd := hUd _ (e.map_target hy)
  have h1 := leviCivitaConnection_apply_inner I hd hX hd
  -- the derivative of `⟪U, U⟫`
  have h2 : mvfderiv I (fun x => (inner ℝ (U x) (U x) : ℝ)) (e.symm y) (X (e.symm y)) =
      fderiv ℝ (fun z => metricInChart I e z u u) y (fieldInChart I e X y) := by
    have h3 : (fun x => (inner ℝ (U x) (U x) : ℝ)) ∘ e.symm =ᶠ[𝓝 y]
        fun z => metricInChart I e z u u := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      rw [Function.comp_apply, hU z hz, metricInChart_apply]
    rw [← h3.fderiv_eq, fderiv_comp_chart_symm he _ hy, ContinuousLinearMap.comp_apply,
      he.chartDerivSymm_fieldInChart X hy]
  -- the bracket
  have h4 : mlieBracket I U X (e.symm y) =
      chartDerivSymm I e y (fderiv ℝ (fieldInChart I e X) y u) := by
    rw [← he.chartDerivSymm_fieldInChart (mlieBracket I U X) hy,
      he.fieldInChart_mlieBracket hy hd hX, lieBracket_eq]
    have h5 : fieldInChart I e U =ᶠ[𝓝 y] fun _ => u := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz using hUc z hz
    simp only [h5.fderiv_eq, hUc y hy, fderiv_fun_const, _root_.zero_apply, sub_zero]
  have h6 : (fun x => (inner ℝ (X x) (U x) : ℝ)) = fun x => inner ℝ (U x) (X x) :=
    funext fun x => real_inner_comm _ _
  rw [mlieBracket_self, mlieBracket_swap (V := X) (W := U), h6] at h1
  simp only [Pi.zero_apply, Pi.neg_apply, inner_zero_right, inner_neg_right] at h1
  rw [h2, h4, hU y hy] at h1
  rw [h1, metricInChart_apply, real_inner_comm]
  ring

variable (I) in
/-- **The divergence of a vector field**, the trace of `v ↦ ∇_v X`. -/
def divAt (X : ∀ x : M, TangentSpace I x) (x : M) : ℝ :=
  ∑ i, inner ℝ (leviCivitaConnection I M X x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)

/-- The Laplacian is the divergence of the gradient. -/
theorem laplaceAt_eq_divAt_gradAt (f : M → ℝ) (x : M) :
    laplaceAt I f x = divAt I (gradAt I f) x := rfl

/-- **The divergence in a chart**: `∑ ∂ᵢ (ρ ξⁱ) = ρ div X` for the density `ρ = √det g` and the
expression `ξ` of `X`. -/
theorem IsSmoothChart.trace_fderiv_smul_fieldInChart (he : IsSmoothChart I e) (hy : y ∈ e.target)
    {X : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    LinearMap.trace ℝ E
      (fderiv ℝ (fun z => chartDensity I e z • fieldInChart I e X z) y).toLinearMap =
      chartDensity I e y * divAt I X (e.symm y) := by
  have hyx := e.map_target hy
  -- a basis of the model space that is orthonormal for the metric at `y`
  let w : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I (e.symm y)) :=
    stdOrthonormalBasis ℝ (TangentSpace I (e.symm y))
  let c : Basis (Fin (finrank ℝ E)) ℝ E := w.toBasis.map (he.mfderivEquiv hyx).toLinearEquiv
  have hcw : ∀ i, chartDerivSymm I e y (c i) = w i := fun i => by
    have h1 : c i = mfderiv I 𝓘(ℝ, E) e (e.symm y) (w i) := by
      rw [Basis.map_apply, w.coe_toBasis]
      rfl
    rw [h1]
    exact he.chartDerivSymm_mfderiv hy (w i)
  have hc : ∀ i j, metricInChart I e y (c i) (c j) = if i = j then 1 else 0 := fun i j => by
    rw [metricInChart_apply, hcw, hcw]
    exact orthonormal_iff_ite.1 w.orthonormal i j
  have hg : DifferentiableAt ℝ (metricInChart I e) y :=
    ((isContDiffMetric_of_isContMDiffRiemannianBundle (I := I) (M := M) (k := 1) (by simp) e
      he).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt one_ne_zero
  have hξ : DifferentiableAt ℝ (fieldInChart I e X) y :=
    ((hX.contDiffOn_fieldInChart he (by simp)).contDiffAt
      (e.open_target.mem_nhds hy)).differentiableAt one_ne_zero
  obtain ⟨h1, h2⟩ := ContinuousLinearMap.fderiv_gramDensity hg (finBasis ℝ E) c hc
  -- the trace of a linear map in the basis `c`
  have h3 : ∀ L : E →L[ℝ] E, LinearMap.trace ℝ E L.toLinearMap =
      ∑ i, metricInChart I e y (L (c i)) (c i) := fun L => by
    rw [LinearMap.trace_eq_matrix_trace ℝ c, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    conv_rhs => rw [← c.sum_repr (L (c i))]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, hc, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have h4 : HasFDerivAt (fun z => chartDensity I e z • fieldInChart I e X z)
      (chartDensity I e y • fderiv ℝ (fieldInChart I e X) y +
        (fderiv ℝ (chartDensity I e) y).smulRight (fieldInChart I e X y)) y :=
    h1.hasFDerivAt.smul hξ.hasFDerivAt
  have h5 : LinearMap.trace ℝ E ((fderiv ℝ (chartDensity I e) y).smulRight
      (fieldInChart I e X y)).toLinearMap =
      fderiv ℝ (chartDensity I e) y (fieldInChart I e X y) :=
    LinearMap.trace_smulRight _ _
  have h6 : fderiv ℝ (chartDensity I e) y (fieldInChart I e X y) = chartDensity I e y *
      (2⁻¹ * ∑ i, fderiv ℝ (fun z => metricInChart I e z (c i) (c i)) y (fieldInChart I e X y)) :=
    h2 _
  have h7 : divAt I X (e.symm y) =
      ∑ i, inner ℝ (leviCivitaConnection I M X (e.symm y) (w i)) (w i) := rfl
  have h8 : ∀ i, inner ℝ (leviCivitaConnection I M X (e.symm y) (w i)) (w i) =
      2⁻¹ * fderiv ℝ (fun z => metricInChart I e z (c i) (c i)) y (fieldInChart I e X y) +
        metricInChart I e y (fderiv ℝ (fieldInChart I e X) y (c i)) (c i) := fun i => by
    rw [← hcw]
    exact he.inner_leviCivitaConnection_self hy (hX.mdifferentiable one_ne_zero _) (c i)
  rw [h4.fderiv, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, h5, h6, h3, h7]
  simp only [h8]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul]
  ring

end riemannian
