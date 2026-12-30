/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Frame
import Geomlib.Manifold.Riemannian.SmoothMetric

/-!
# The inner product of forms in a chart

Let `e` be a smooth chart of a Riemannian manifold `M`, and `A : V ≃L[ℝ] E` a linear isomorphism of
a Euclidean space `V` onto the model space. The composition of `e` with the inverse of `A` is a
chart with values in `V`. In this chart the inner product of two forms of degree `n` at the point
with the coordinates `z` is `⟨a, G b⟩`, where `a` and `b` are the expressions of the two forms,
`⟨ , ⟩` is the inner product of `V`, and `G` is a field of linear maps, the Gram matrix of the inner
product on the forms of degree `n`. The map `G` is the composition with the inverse of the metric.

## Main definitions and statements

* `frameOperator v`: the map `u ↦ ∑ ⟨v i, u⟩ v i`, for a finite family of vectors.
* `formInner_comp_frameOperator`: `⟨α, β ∘ frameOperator v⟩ = (1 / n!) ∑ ⟨α (v ∘ i), β (v ∘ i)⟩`.
* `formInLinearChart I e A ω`: the expression of `ω` in the chart `A⁻¹ ∘ e`.
* `chartCometric I e A y`: the inverse of the metric (`metricInChart_chartCometric`).
* `formGram I e A F n y`: the map `G`, with `formInner_formGram`; it is symmetric
  (`formInner_formGram_comm`), positive (`formGram_pos`), and `formGramInv` is its inverse.
* `formGram_eq_id`: `G` is the identity at a given point if `A` is an isometry for the metric at
  this point, for example `chartFrameEquiv`.
* `IsContDiffMetric.contDiffOn_formGram`, `IsContDiffMetric.contDiffOn_formGramInv`: for a metric of
  class `C^k` the two maps are of class `C^k`.
-/

open Set Module Bundle Finset
open scoped Manifold Topology Nat

/-! ### The operator of a finite family of vectors -/

section frameOperator

variable {V F ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [Fintype ι] {n : ℕ}

/-- The operator `u ↦ ∑ ⟨v i, u⟩ v i` of a finite family of vectors. -/
noncomputable def frameOperator (v : ι → V) : V →L[ℝ] V :=
  ∑ i, (innerSL ℝ (v i)).smulRight (v i)

theorem frameOperator_apply (v : ι → V) (u : V) :
    frameOperator v u = ∑ i, inner ℝ (v i) u • v i := by
  simp [frameOperator, _root_.sum_apply]

/-- For an orthonormal basis the operator is the identity. -/
theorem frameOperator_orthonormalBasis (b : OrthonormalBasis ι ℝ V) :
    frameOperator b = ContinuousLinearMap.id ℝ V := by
  ext u
  rw [frameOperator_apply]
  exact b.sum_repr' u

theorem inner_frameOperator_left (v : ι → V) (u w : V) :
    inner ℝ (frameOperator v u) w = ∑ i, inner ℝ (v i) u * inner ℝ (v i) w := by
  simp [frameOperator_apply, sum_inner, real_inner_smul_left]

theorem inner_frameOperator_comm (v : ι → V) (u w : V) :
    inner ℝ (frameOperator v u) w = inner ℝ u (frameOperator v w) := by
  rw [inner_frameOperator_left, real_inner_comm, inner_frameOperator_left]
  exact sum_congr rfl fun i _ => mul_comm _ _

variable [FiniteDimensional ℝ V] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F]

/-- **The composition with the operator of a family** in the inner product of forms: the sum over
the tuples of vectors of the family. -/
theorem formInner_comp_frameOperator (v : ι → V) (α β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 α (β.compContinuousLinearMap (frameOperator v)) =
      (n ! : 𝕜)⁻¹ * ∑ i : Fin n → ι, inner 𝕜 (α (v ∘ i)) (β (v ∘ i)) := by
  classical
  let c := stdOrthonormalBasis ℝ V
  have h1 : ∀ j : Fin n → Fin (finrank ℝ V), β (fun k => frameOperator v (c (j k))) =
      ∑ i : Fin n → ι, (∏ k, inner ℝ (v (i k)) (c (j k))) • β (v ∘ i) := fun j => by
    simp only [frameOperator_apply]
    refine (β.toMultilinearMap.map_sum fun k i => inner ℝ (v i) (c (j k)) • v i).trans ?_
    exact sum_congr rfl fun i _ => β.toMultilinearMap.map_smul_univ _ _
  have h2 : ∀ i : Fin n → ι, α (v ∘ i) =
      ∑ j : Fin n → Fin (finrank ℝ V), (∏ k, inner ℝ (v (i k)) (c (j k))) • α (c ∘ j) := fun i => by
    have h3 : v ∘ i = fun k => ∑ j, inner ℝ (v (i k)) (c j) • c j := funext fun k => by
      simp only [Function.comp_apply]
      conv_lhs => rw [← c.sum_repr' (v (i k))]
      exact sum_congr rfl fun j _ => by rw [real_inner_comm]
    rw [h3]
    refine (α.toMultilinearMap.map_sum fun k j => inner ℝ (v (i k)) (c j) • c j).trans ?_
    exact sum_congr rfl fun j _ => α.toMultilinearMap.map_smul_univ _ _
  have hl : ∀ (r : ℝ) (x y : F), inner 𝕜 (r • x) y = (r : 𝕜) * inner 𝕜 x y := fun r x y => by
    rw [← algebraMap_smul 𝕜 r x, inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
  have hr : ∀ (r : ℝ) (x y : F), inner 𝕜 x (r • y) = (r : 𝕜) * inner 𝕜 x y := fun r x y => by
    rw [← algebraMap_smul 𝕜 r y, inner_smul_right, RCLike.algebraMap_eq_ofReal]
  rw [formInner_eq c]
  refine congrArg _ ?_
  simp only [h2, sum_inner, hl]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine (congrArg (inner 𝕜 (α (c ∘ j))) (h1 j)).trans ?_
  simp only [inner_sum, hr]

end frameOperator

/-! ### The expression of a form in a chart with values in a Euclidean space -/

section chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {e : OpenPartialHomeomorph M E} {A : V ≃L[ℝ] E}

variable (I) in
/-- The expression of a form in the chart `A⁻¹ ∘ e` with values in `V`. -/
noncomputable def formInLinearChart (e : OpenPartialHomeomorph M E) (A : V ≃L[ℝ] E)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (z : V) : V [⋀^Fin n]→L[ℝ] F :=
  (formInChart I e ω (A z)).compContinuousLinearMap (A : V →L[ℝ] E)

theorem formInLinearChart_eq_formPullback (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formInLinearChart I e A ω = formPullback A (formInChart I e ω) := by
  funext z
  rw [formPullback, A.fderiv]
  rfl

theorem formInLinearChart_eq_zero_iff (he : IsSmoothChart I e)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {z : V} (hz : A z ∈ e.target) :
    formInLinearChart I e A ω z = 0 ↔ ω (e.symm (A z)) = 0 := by
  rw [← formInChart_eq_zero_iff he hz]
  refine ⟨fun h => ?_, fun h => by rw [formInLinearChart, h]; rfl⟩
  ext w
  have h1 := DFunLike.congr_fun h fun i => A.symm (w i)
  simpa [formInLinearChart, Function.comp_def] using h1

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]

/-! ### The inverse of the metric -/

variable (I) in
/-- **The inverse of the metric** in the chart `A⁻¹ ∘ e`, at the point with the coordinate `y` in
the chart `e`: a linear map of `V`. -/
noncomputable def chartCometric (e : OpenPartialHomeomorph M E) (A : V ≃L[ℝ] E) (y : E) :
    V →L[ℝ] V :=
  frameOperator fun i => A.symm (chartFrame I e y (EuclideanSpace.basisFun _ ℝ i))

theorem inner_chartCometric_comm (y : E) (u w : V) :
    inner ℝ (chartCometric I e A y u) w = inner ℝ u (chartCometric I e A y w) :=
  inner_frameOperator_comm _ u w

/-- The frame of a chart is a linear isomorphism. -/
theorem bijective_chartFrame (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target) :
    Function.Bijective (chartFrame I e y) := by
  have hx := e.map_target hy
  have h1 : (chartFrame I e y : _ → E) = he.mfderivEquiv hx ∘ chartFrameIso he hx := by
    funext u
    rw [Function.comp_apply, mfderivEquiv_chartFrameIso, e.right_inv hy]
  rw [h1]
  exact (he.mfderivEquiv hx).bijective.comp (chartFrameIso he hx).bijective

/-- The frame of a chart at the point with the coordinate `y`, as a linear isomorphism of the
Euclidean space onto `E`. By `metricInChart_chartFrame` it is an isometry for the metric at this
point. -/
noncomputable def chartFrameEquiv (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target) :
    EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (chartFrame I e y : _ →ₗ[ℝ] E)
    (bijective_chartFrame he hy)).toContinuousLinearEquiv

@[simp]
theorem chartFrameEquiv_apply (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target)
    (u : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    chartFrameEquiv he hy u = chartFrame I e y u := rfl

/-- **`chartCometric` is the inverse of the metric**: `g (A (P u), A w) = ⟨u, w⟩`. -/
theorem metricInChart_chartCometric (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target)
    (u w : V) : metricInChart I e y (A (chartCometric I e A y u)) (A w) = inner ℝ u w := by
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  obtain ⟨w', hw⟩ := (bijective_chartFrame he hy).2 (A w)
  have hw2 : w = A.symm (chartFrame I e y w') := by rw [hw, A.symm_apply_apply]
  have h1 : A (chartCometric I e A y u) = chartFrame I e y
      (∑ i, inner ℝ (A.symm (chartFrame I e y (b i))) u • b i) := by
    rw [chartCometric, frameOperator_apply]
    simp only [_root_.map_sum, _root_.map_smul, A.apply_symm_apply]
    rfl
  rw [h1, ← hw, metricInChart_chartFrame he hy, sum_inner]
  simp only [real_inner_smul_left]
  conv_rhs => rw [hw2, ← b.sum_repr' w']
  simp only [_root_.map_sum, _root_.map_smul, inner_sum, real_inner_smul_right]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm u, mul_comm]

theorem injective_chartCometric (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target) :
    Function.Injective (chartCometric I e A y) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h1 := metricInChart_chartCometric (A := A) he hy u u
  rw [hu, _root_.map_zero, _root_.map_zero, _root_.zero_apply] at h1
  exact inner_self_eq_zero.1 h1.symm

variable [FiniteDimensional ℝ V]

theorem isInvertible_chartCometric (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target) :
    (chartCometric I e A y).IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (chartCometric I e A y : V →ₗ[ℝ] V)
    (injective_chartCometric he hy)).toContinuousLinearEquiv, by ext u; rfl⟩

/-- The inverse of `chartCometric` is the metric. -/
theorem inner_inverse_chartCometric (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target)
    (u w : V) :
    inner ℝ ((chartCometric I e A y).inverse u) w = metricInChart I e y (A u) (A w) := by
  rw [← metricInChart_chartCometric (A := A) he hy]
  exact congrArg (fun q => metricInChart I e y (A q) (A w))
    ((isInvertible_chartCometric he hy).self_apply_inverse u)

omit [FiniteDimensional ℝ V] in
/-- The inverse of a metric of class `C^k` is of class `C^k`. -/
theorem IsContDiffMetric.contDiffOn_chartCometric {k : WithTop ℕ∞} (hg : IsContDiffMetric I M k)
    (he : IsSmoothChart I e) : ContDiffOn ℝ k (chartCometric I e A) e.target := by
  have h1 : ∀ i, ContDiffOn ℝ k
      (fun y => A.symm (chartFrame I e y (EuclideanSpace.basisFun _ ℝ i))) e.target := fun i =>
    A.symm.contDiff.comp_contDiffOn
      ((contDiffOn_chartFrame he (hg e he)).clm_apply contDiffOn_const)
  have h2 := ContDiffOn.sum (s := Finset.univ) fun i _ =>
    ((innerSL ℝ).contDiff.comp_contDiffOn (h1 i)).smulRight (h1 i)
  exact h2

theorem IsContDiffMetric.contDiffOn_inverse_chartCometric {k : WithTop ℕ∞}
    (hg : IsContDiffMetric I M k) (he : IsSmoothChart I e) :
    ContDiffOn ℝ k (fun y => (chartCometric I e A y).inverse) e.target := by
  have := FiniteDimensional.completeSpace ℝ V
  intro y hy
  obtain ⟨L, hL⟩ := isInvertible_chartCometric (A := A) he hy
  have h1 := contDiffAt_map_inverse (n := k) L
  rw [hL] at h1
  exact h1.comp_contDiffWithinAt y (hg.contDiffOn_chartCometric he y hy)

/-! ### The Gram matrix of the inner product of forms -/

variable (I F n) in
/-- **The Gram matrix `G` of the inner product on the forms of degree `n`** in the chart `A⁻¹ ∘ e`,
at the point with the coordinate `y` in the chart `e`: `⟨α, β⟩ = ⟨a, G b⟩` for the expressions `a`
and `b` of the forms, by `formInner_formGram`. -/
noncomputable def formGram (e : OpenPartialHomeomorph M E) (A : V ≃L[ℝ] E) (y : E) :
    (V [⋀^Fin n]→L[ℝ] F) →L[ℝ] V [⋀^Fin n]→L[ℝ] F :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (chartCometric I e A y)

variable (I F n) in
/-- The inverse of `formGram`. -/
noncomputable def formGramInv (e : OpenPartialHomeomorph M E) (A : V ≃L[ℝ] E) (y : E) :
    (V [⋀^Fin n]→L[ℝ] F) →L[ℝ] V [⋀^Fin n]→L[ℝ] F :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (chartCometric I e A y).inverse

omit [FiniteDimensional ℝ V] in
theorem formGram_apply (y : E) (a : V [⋀^Fin n]→L[ℝ] F) (w : Fin n → V) :
    formGram I F n e A y a w = a fun i => chartCometric I e A y (w i) := rfl

theorem formGram_formGramInv (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target)
    (a : V [⋀^Fin n]→L[ℝ] F) : formGram I F n e A y (formGramInv I F n e A y a) = a := by
  ext w
  exact congrArg a (funext fun i =>
    (isInvertible_chartCometric he hy).inverse_apply_self (w i))

theorem formGramInv_formGram (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target)
    (a : V [⋀^Fin n]→L[ℝ] F) : formGramInv I F n e A y (formGram I F n e A y a) = a := by
  ext w
  exact congrArg a (funext fun i =>
    (isInvertible_chartCometric he hy).self_apply_inverse (w i))

omit [FiniteDimensional ℝ V] in
/-- **If `A` is an isometry for the metric at a point, then the Gram matrix is `1` there.** For the
existence of `A` see `chartFrameEquiv`. -/
theorem formGram_eq_id (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target)
    (hA : ∀ u w, metricInChart I e y (A u) (A w) = inner ℝ u w) :
    formGram I F n e A y = ContinuousLinearMap.id ℝ _ := by
  have h1 : chartCometric I e A y = ContinuousLinearMap.id ℝ V := by
    ext u
    refine ext_inner_right ℝ fun w => ?_
    rw [← hA, metricInChart_chartCometric he hy]
    rfl
  ext a w
  rw [formGram_apply, h1]
  rfl

section smooth

variable {k : WithTop ℕ∞}

omit [FiniteDimensional ℝ V] in
/-- **For a metric of class `C^k` the Gram matrix is of class `C^k`**, in the norm of the
operators. -/
theorem IsContDiffMetric.contDiffOn_formGram (hg : IsContDiffMetric I M k)
    (he : IsSmoothChart I e) : ContDiffOn ℝ k (formGram I F n e A) e.target :=
  contDiff_compContinuousLinearMapCLM.comp_contDiffOn (hg.contDiffOn_chartCometric he)

theorem IsContDiffMetric.contDiffOn_formGramInv (hg : IsContDiffMetric I M k)
    (he : IsSmoothChart I e) : ContDiffOn ℝ k (formGramInv I F n e A) e.target :=
  contDiff_compContinuousLinearMapCLM.comp_contDiffOn (hg.contDiffOn_inverse_chartCometric he)

end smooth

section inner

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {𝕜 : Type*} [RCLike 𝕜]
  [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- **The inner product of two forms in a chart** is `⟨a, G b⟩`, where `a` and `b` are the
expressions of the forms and the inner product is that of the Euclidean space `V`. -/
theorem formInner_formGram (he : IsSmoothChart I e)
    (α β : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) {z : V} (hz : A z ∈ e.target) :
    formInner 𝕜 (formInLinearChart I e A α z)
      (formGram I F n e A (A z) (formInLinearChart I e A β z)) =
        formInner 𝕜 (α (e.symm (A z))) (β (e.symm (A z))) := by
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  have hx := e.map_target hz
  have h1 : ∀ (γ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (i : Fin n → Fin (finrank ℝ E)),
      formInLinearChart I e A γ z ((fun i => A.symm (chartFrame I e (A z) (b i))) ∘ i) =
        γ (e.symm (A z)) (b.map (chartFrameIso he hx) ∘ i) := fun γ i => by
    have h2 := formInChart_apply_chart he hx γ
    rw [e.right_inv hz] at h2
    rw [formInLinearChart, h2]
    refine congrArg (γ (e.symm (A z))) (funext fun k => ?_)
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
    have h3 := mfderivEquiv_chartFrameIso he hx (b (i k))
    rw [e.right_inv hz] at h3
    exact (A.apply_symm_apply _).trans h3.symm
  refine (formInner_comp_frameOperator _ _ _).trans ?_
  rw [formInner_eq (b.map (chartFrameIso he hx))]
  simp only [← h1]
  rfl

/-- The Gram matrix is symmetric. -/
theorem formInner_formGram_comm (y : E) (a b : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 (formGram I F n e A y a) b = formInner 𝕜 a (formGram I F n e A y b) := by
  have h1 : formInner 𝕜 a (formGram I F n e A y b) = _ := formInner_comp_frameOperator _ a b
  have h2 : formInner 𝕜 b (formGram I F n e A y a) = _ := formInner_comp_frameOperator _ b a
  rw [← formInner_conj_symm, h1, h2, _root_.map_mul, _root_.map_sum]
  simp only [inner_conj_symm, map_inv₀, map_natCast]

/-- The Gram matrix is positive definite. -/
theorem formGram_pos (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target)
    {a : V [⋀^Fin n]→L[ℝ] F} (ha : a ≠ 0) :
    0 < RCLike.re (formInner 𝕜 a (formGram I F n e A y a)) := by
  -- the form on `M` with the constant expression `a`
  let c : E → E [⋀^Fin n]→L[ℝ] F := fun _ => a.compContinuousLinearMap (A.symm : E →L[ℝ] V)
  have hz : A (A.symm y) ∈ e.target := by rwa [A.apply_symm_apply]
  have h1 : formInLinearChart I e A (ofChart I e c) (A.symm y) = a := by
    rw [formInLinearChart, formInChart_ofChart he c hz]
    ext w
    simp [c, Function.comp_def]
  have h2 := formInner_formGram (𝕜 := 𝕜) he (ofChart I e c) (ofChart I e c) hz
  rw [h1, A.apply_symm_apply] at h2
  rw [h2, ← formNorm_sq_eq_re]
  refine pow_pos (lt_of_le_of_ne (formNorm_nonneg _) (Ne.symm fun h => ha ?_)) 2
  rw [← h1, formInLinearChart_eq_zero_iff he hz, A.apply_symm_apply]
  exact formNorm_eq_zero_iff.1 h

end inner

end chart
