/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Pullback
import Geomlib.Manifold.SmoothChart
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differential forms on a manifold, seen in charts

A differential form of degree `n` on `M` with values in `F` is a family `ω x` of alternating maps on
the tangent spaces. `formInChart I e ω` is its expression in the chart `e`, the pullback of `ω`
under `e.symm`; it is a form on the vector space `E`.

## Main statements

* `formInChart_mpullbackForm`: the pullback of a form under a map `f : M → N` is, in charts, the
  pullback under the expression of `f` in the charts.
* `formInChart_eq_formPullback`: the expressions in two charts differ by the pullback under the
  transition map.
* `ofChart I e α`: the form on `M` with a given expression `α` in the chart `e`;
  `formInChart_ofChart` and `ofChart_formInChart` say that the two operations are inverse.
* `formInChart_interiorChartAt`: in Mathlib's chart at `x` the form at `x` is `ω x` itself.
* `formInChart_refl`: on a vector space, in the identity chart, nothing changes.
-/

open Set Filter
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of the inverse of a chart at the point `y`, as a linear map from `E` to the
tangent space at the point `e.symm y` of `M`. -/
noncomputable def chartDerivSymm (e : OpenPartialHomeomorph M E) (y : E) :
    E →L[ℝ] TangentSpace I (e.symm y) :=
  mfderiv 𝓘(ℝ, E) I e.symm y ∘L
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap

/-- The expression of a differential form in a chart. -/
noncomputable def formInChart (e : OpenPartialHomeomorph M E)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (y : E) : E [⋀^Fin n]→L[ℝ] F :=
  (ω (e.symm y)).compContinuousLinearMap (chartDerivSymm I e y)

variable {I} {e e' : OpenPartialHomeomorph M E}

theorem IsSmoothChart.bijective_chartDerivSymm (he : IsSmoothChart I e) {y : E}
    (hy : y ∈ e.target) : Function.Bijective (chartDerivSymm I e y) :=
  (he.mdifferentiable.symm.mfderiv_bijective hy).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.bijective

variable {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

theorem formInChart_apply (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (y : E)
    (v : Fin n → E) :
    formInChart I e ω y v = ω (e.symm y) fun i => chartDerivSymm I e y (v i) := rfl

/-- A form at a point of `M`, evaluated at vectors of `E`, depends on the point only. This is used
to rewrite the point; the tangent spaces are equal by definition. -/
private theorem form_congr_point (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) {p q : M}
    (h : p = q) (w : Fin n → E) :
    ω p (fun i => (w i : TangentSpace I p)) = ω q (fun i => (w i : TangentSpace I q)) := by
  subst h
  rfl

/-- A function on `M` is differentiable at a point if and only if its expression in a smooth chart
is. -/
theorem mdifferentiableAt_iff_comp_chart_symm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (he : IsSmoothChart I e) (χ : M → G) {y : E} (hy : y ∈ e.target) :
    MDifferentiableAt I 𝓘(ℝ, G) χ (e.symm y) ↔ DifferentiableAt ℝ (χ ∘ e.symm) y := by
  refine ⟨fun h => (h.comp y (he.mdifferentiableAt_symm hy)).differentiableAt, fun hd => ?_⟩
  have h3 : MDifferentiableAt I 𝓘(ℝ, G) ((χ ∘ e.symm) ∘ e) (e.symm y) := by
    refine MDifferentiableAt.comp (e.symm y) (I' := 𝓘(ℝ, E)) ?_
      (he.mdifferentiableAt (e.map_target hy))
    rw [e.right_inv hy]
    exact hd.mdifferentiableAt
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (e.map_target hy)] with x hx
  exact congrArg χ (e.left_inv hx).symm

/-- The derivative of a function on `M` in a chart. It holds at every point of the chart, also where
the function is not differentiable: there both sides are `0`. -/
theorem fderiv_comp_chart_symm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (he : IsSmoothChart I e) (χ : M → G) {y : E} (hy : y ∈ e.target) :
    fderiv ℝ (χ ∘ e.symm) y = mvfderiv I χ (e.symm y) ∘L chartDerivSymm I e y := by
  by_cases h : MDifferentiableAt I 𝓘(ℝ, G) χ (e.symm y)
  · have h2 := mfderiv_comp y h (he.mdifferentiableAt_symm hy)
    rw [mfderiv_eq_fderiv] at h2
    exact h2
  · rw [mvfderiv_zero_of_not_mdifferentiableAt h, fderiv_zero_of_not_differentiableAt
      fun hd => h ((mdifferentiableAt_iff_comp_chart_symm he χ hy).2 hd)]
    rfl

/-- The derivative of a function on `M` at a point is determined in one smooth chart. As in
`fderiv_comp_chart_symm`, the function need not be differentiable. -/
theorem mvfderiv_eq_fderiv_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (he : IsSmoothChart I e) (χ : M → G) {x : M} (hx : x ∈ e.source) :
    mvfderiv I χ x =
      fderiv ℝ (χ ∘ e.symm) (e x) ∘L (he.mfderivEquiv hx : TangentSpace I x →L[ℝ] E) := by
  have key : ∀ {p q : M} (_ : p = q) (w : E),
      mvfderiv I χ p (w : TangentSpace I p) = mvfderiv I χ q (w : TangentSpace I q) := by
    rintro p _ rfl w
    rfl
  ext v
  rw [fderiv_comp_chart_symm he χ (e.map_source hx)]
  refine Eq.trans ?_ (key (e.left_inv hx) (chartDerivSymm I e (e x) (he.mfderivEquiv hx v))).symm
  exact congrArg (mvfderiv I χ x) ((he.mfderivEquiv hx).symm_apply_apply v).symm

/-! ### Rules -/

@[simp]
theorem formInChart_zero (e : OpenPartialHomeomorph M E) :
    formInChart I e (fun x => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F)) = fun _ => 0 := rfl

theorem formInChart_add (e : OpenPartialHomeomorph M E)
    (ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formInChart I e (fun x => ω x + ω' x) = formInChart I e ω + formInChart I e ω' := rfl

theorem formInChart_neg (e : OpenPartialHomeomorph M E)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formInChart I e (fun x => -ω x) = -formInChart I e ω := rfl

theorem formInChart_sub (e : OpenPartialHomeomorph M E)
    (ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formInChart I e (fun x => ω x - ω' x) = formInChart I e ω - formInChart I e ω' := rfl

/-- A form times a function. The scalars may be real or, if `F` is a complex space, complex. -/
theorem formInChart_smul {R : Type*} [Monoid R] [DistribMulAction R F] [ContinuousConstSMul R F]
    [SMulCommClass ℝ R F] (e : OpenPartialHomeomorph M E) (χ : M → R)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (y : E) :
    formInChart I e (fun x => χ x • ω x) y = χ (e.symm y) • formInChart I e ω y := rfl

theorem formInChart_oneWedge (e : OpenPartialHomeomorph M E) (ℓ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (y : E) :
    formInChart I e (fun x => oneWedge (ℓ x) (ω x)) y =
      oneWedge (ℓ (e.symm y) ∘L chartDerivSymm I e y) (formInChart I e ω y) :=
  ContinuousAlternatingMap.oneWedge_compContinuousLinearMap _ _ _

/-- The expression at the point `e x` is `ω x`, transported by the derivative of the chart. -/
theorem formInChart_apply_chart (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formInChart I e ω (e x) =
      (ω x).compContinuousLinearMap ((he.mfderivEquiv hx).symm : E →L[ℝ] TangentSpace I x) := by
  ext v
  exact form_congr_point ω (e.left_inv hx) fun i => (chartDerivSymm I e (e x) (v i) : E)

/-- A form at a point is determined by its expression in a chart. -/
theorem formInChart_apply_chart_inj (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source) :
    formInChart I e ω (e x) = formInChart I e ω' (e x) ↔ ω x = ω' x := by
  rw [formInChart_apply_chart he hx, formInChart_apply_chart he hx]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  ext v
  have h1 := congrArg (fun α => α fun i => he.mfderivEquiv hx (v i)) h
  simpa [Function.comp_def] using h1

theorem formInChart_apply_chart_eq_zero (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source) :
    formInChart I e ω (e x) = 0 ↔ ω x = 0 :=
  formInChart_apply_chart_inj (ω' := fun _ => 0) he hx

theorem formInChart_eq_zero_iff (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target) :
    formInChart I e ω y = 0 ↔ ω (e.symm y) = 0 := by
  have h := formInChart_apply_chart_eq_zero (ω := ω) he (e.map_target hy)
  rwa [e.right_inv hy] at h

/-- **In Mathlib's chart at `x` the expression at the centre is the form at `x`.** (The tangent
space at `x` is `E` by definition, and the chart at `x` has the derivative `1` at `x`.) -/
theorem formInChart_interiorChartAt [IsManifold I ∞ M] [BoundarylessManifold I M]
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) (v : Fin n → E) :
    formInChart I (interiorChartAt I x) ω (extChartAt I x x) v = ω x v := by
  have hx := mem_interiorChartAt_source (I := I) x
  have h := formInChart_apply_chart (isSmoothChart_interiorChartAt x) hx ω
  rw [coe_interiorChartAt] at h
  rw [h]
  refine congrArg (ω x) (funext fun i => ?_)
  refine (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
  have := IsManifold.of_le (I := I) (M := M) (m := 1) (n := ∞) (by simp)
  change (v i : E) = mfderiv I 𝓘(ℝ, E) (extChartAt I x) x (v i)
  rw [mfderiv_extChartAt_self]
  rfl

/-- On a vector space, in the identity chart, the expression of a form is the form. -/
@[simp]
theorem formInChart_refl (ω : E → E [⋀^Fin n]→L[ℝ] F) :
    formInChart 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E) ω = ω := by
  funext y
  ext v
  change ω y (fun i => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : E → E) y (v i) : E)) = ω y v
  rw [mfderiv_id]
  rfl

/-! ### Pullback -/

section pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

variable (I J) in
/-- The pullback of a differential form under a map `f : M → N` of manifolds. -/
noncomputable def mpullbackForm (f : M → N) (ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F)
    (x : M) : TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  (ω (f x)).compContinuousLinearMap (mfderiv I J f x)

@[simp]
theorem mpullbackForm_id (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    mpullbackForm I I id ω = ω := by
  funext x
  ext v
  simp only [mpullbackForm, mfderiv_id]
  rfl

/-- **The derivative of a map in charts.** The derivative of `f`, applied to the coordinate vector
`chartDerivSymm I e y u`, is the coordinate vector for the derivative of the expression of `f` in
the charts. The two sides lie in tangent spaces at `f (e.symm y)`, written in two ways; all tangent
spaces of `N` are the space `E'` by definition. -/
theorem mfderiv_chartDerivSymm {g : OpenPartialHomeomorph N E'} (he : IsSmoothChart I e)
    (hg : IsSmoothChart J g) {f : M → N} {y : E} (hy : y ∈ e.target)
    (hf : MDifferentiableAt I J f (e.symm y)) (hfy : f (e.symm y) ∈ g.source) (u : E) :
    (mfderiv I J f (e.symm y) (chartDerivSymm I e y u) : E') =
      (chartDerivSymm J g ((g ∘ f ∘ e.symm) y) (fderiv ℝ (g ∘ f ∘ e.symm) y u) : E') := by
  have d1 : MDifferentiableAt 𝓘(ℝ, E) J (f ∘ e.symm) y := hf.comp y (he.mdifferentiableAt_symm hy)
  have d2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ f ∘ e.symm) y :=
    (hg.mdifferentiableAt hfy).comp y d1
  have d3 : MDifferentiableAt 𝓘(ℝ, E') J g.symm ((g ∘ f ∘ e.symm) y) :=
    hg.mdifferentiableAt_symm (g.map_source hfy)
  have heq : f ∘ e.symm =ᶠ[𝓝 y] g.symm ∘ (g ∘ f ∘ e.symm) := by
    filter_upwards [d1.continuousAt.preimage_mem_nhds (g.open_source.mem_nhds hfy)] with w hw
    exact (g.left_inv hw).symm
  -- the two derivatives as maps from `E` to `E'`
  have h1 : (mfderiv 𝓘(ℝ, E) J (f ∘ e.symm) y : E →L[ℝ] E') =
      (mfderiv 𝓘(ℝ, E) J (g.symm ∘ (g ∘ f ∘ e.symm)) y : E →L[ℝ] E') := heq.mfderiv_eq
  have h2 : mfderiv 𝓘(ℝ, E) J (f ∘ e.symm) y =
      (mfderiv I J f (e.symm y)).comp (mfderiv 𝓘(ℝ, E) I e.symm y) :=
    mfderiv_comp y hf (he.mdifferentiableAt_symm hy)
  have h3 : mfderiv 𝓘(ℝ, E) J (g.symm ∘ (g ∘ f ∘ e.symm)) y =
      (mfderiv 𝓘(ℝ, E') J g.symm ((g ∘ f ∘ e.symm) y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ f ∘ e.symm) y) := mfderiv_comp y d3 d2
  have h4 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ f ∘ e.symm) y : E →L[ℝ] E') =
      fderiv ℝ (g ∘ f ∘ e.symm) y := by
    rw [mfderiv_eq_fderiv]
    rfl
  have h5 := congrArg (fun L : E →L[ℝ] E' => L u) (h2.symm.trans (h1.trans h3))
  refine h5.trans ?_
  change (mfderiv 𝓘(ℝ, E') J g.symm ((g ∘ f ∘ e.symm) y))
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ f ∘ e.symm) y : E →L[ℝ] E') u) = _
  rw [h4]
  rfl

/-- **The pullback in charts** is the pullback under the expression of the map in the charts. -/
theorem formInChart_mpullbackForm {g : OpenPartialHomeomorph N E'} (he : IsSmoothChart I e)
    (hg : IsSmoothChart J g) {f : M → N} (ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F) {y : E}
    (hy : y ∈ e.target) (hf : MDifferentiableAt I J f (e.symm y)) (hfy : f (e.symm y) ∈ g.source) :
    formInChart I e (mpullbackForm I J f ω) y =
      formPullback (g ∘ f ∘ e.symm) (formInChart J g ω) y := by
  ext v
  refine (form_congr_point ω (g.left_inv hfy).symm
    fun i => (mfderiv I J f (e.symm y) (chartDerivSymm I e y (v i)) : E')).trans ?_
  exact congrArg _ (funext fun i => mfderiv_chartDerivSymm he hg hy hf hfy (v i))

end pullback

/-- The coordinate vectors in two charts differ by the derivative of the transition map. -/
theorem chartDerivSymm_transition (he : IsSmoothChart I e) (he' : IsSmoothChart I e') {y : E}
    (hy : y ∈ chartSet e' e.source) (u : E) :
    (chartDerivSymm I e' y u : E) =
      (chartDerivSymm I e ((e ∘ e'.symm) y) (fderiv ℝ (e ∘ e'.symm) y u) : E) := by
  have h := mfderiv_chartDerivSymm he' he (f := id) hy.1 mdifferentiableAt_id hy.2 u
  rw [mfderiv_id] at h
  exact h

/-- **The expressions in two charts differ by the pullback under the transition map.** -/
theorem formInChart_eq_formPullback (he : IsSmoothChart I e) (he' : IsSmoothChart I e')
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) {y : E} (hy : y ∈ chartSet e' e.source) :
    formInChart I e' ω y = formPullback (e ∘ e'.symm) (formInChart I e ω) y := by
  have h := formInChart_mpullbackForm he' he (f := id) ω hy.1 mdifferentiableAt_id hy.2
  rwa [mpullbackForm_id] at h

/-! ### The form with a given expression in a chart -/

variable (I) in
open Classical in
/-- The form on `M` that has the expression `α` in the chart `e`, and is `0` outside the source of
the chart. -/
noncomputable def ofChart (e : OpenPartialHomeomorph M E) (α : E → E [⋀^Fin n]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  if x ∈ e.source then
    (α (e x)).compContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)).toContinuousLinearMap ∘L
        mfderiv I 𝓘(ℝ, E) e x)
  else 0

theorem ofChart_of_notMem (α : E → E [⋀^Fin n]→L[ℝ] F) {x : M} (hx : x ∉ e.source) :
    ofChart I e α x = 0 := ite_eq_right hx

theorem ofChart_of_mem (he : IsSmoothChart I e) (α : E → E [⋀^Fin n]→L[ℝ] F) {x : M}
    (hx : x ∈ e.source) :
    ofChart I e α x =
      (α (e x)).compContinuousLinearMap (he.mfderivEquiv hx : TangentSpace I x →L[ℝ] E) :=
  ite_eq_left hx

theorem formInChart_ofChart (he : IsSmoothChart I e) (α : E → E [⋀^Fin n]→L[ℝ] F) {y : E}
    (hy : y ∈ e.target) : formInChart I e (ofChart I e α) y = α y := by
  have hx := e.map_target hy
  have h := formInChart_apply_chart he hx (ofChart I e α)
  rw [ofChart_of_mem he α hx, e.right_inv hy] at h
  rw [h]
  ext v
  simp [Function.comp_def]

theorem ofChart_formInChart (he : IsSmoothChart I e)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) {x : M} (hx : x ∈ e.source) :
    ofChart I e (formInChart I e ω) x = ω x := by
  rw [ofChart_of_mem he _ hx, formInChart_apply_chart he hx]
  ext v
  simp [Function.comp_def]

/-! ### The support of a form -/

/-- The support of a differential form: the closure of the set of the points where it is not `0`. -/
def formSupport (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) : Set M := closure {x | ω x ≠ 0}

/-- A differential form with compact support. -/
def HasCompactFormSupport (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) : Prop :=
  IsCompact (formSupport ω)

theorem isClosed_formSupport (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    IsClosed (formSupport ω) := isClosed_closure

theorem eq_zero_of_notMem_formSupport {x : M} (hx : x ∉ formSupport ω) : ω x = 0 := by
  by_contra h
  exact hx (subset_closure h)

/-- A point is outside the support if and only if the form is `0` near it. -/
theorem notMem_formSupport_iff {x : M} : x ∉ formSupport ω ↔ ∀ᶠ y in 𝓝 x, ω y = 0 := by
  rw [formSupport, mem_closure_iff_frequently, not_frequently]
  exact eventually_congr (Eventually.of_forall fun y => not_not)

theorem formSupport_subset_iff {S : Set M} (hS : IsClosed S) :
    formSupport ω ⊆ S ↔ ∀ x ∉ S, ω x = 0 :=
  ⟨fun h _ hx => eq_zero_of_notMem_formSupport fun h' => hx (h h'),
    fun h => closure_minimal (fun x hx => by_contra fun h' => hx (h x h')) hS⟩

/-- The support of a form that is given in a chart. -/
theorem formSupport_ofChart_subset [T2Space M] (he : IsSmoothChart I e)
    {α : E → E [⋀^Fin n]→L[ℝ] F} {K : Set E} (hK : IsCompact K) (hKe : K ⊆ e.target)
    (hα : tsupport α ⊆ K) : formSupport (ofChart I e α) ⊆ e.source ∩ e ⁻¹' K := by
  refine (formSupport_subset_iff (e.isCompact_source_inter_preimage hK hKe).isClosed).2
    fun x hx => ?_
  by_cases hxe : x ∈ e.source
  · have h1 : e x ∉ tsupport α := fun h => hx ⟨hxe, hα h⟩
    rw [ofChart_of_mem he α hxe, image_eq_zero_of_notMem_tsupport h1]
    rfl
  · exact ofChart_of_notMem α hxe

theorem HasCompactFormSupport.of_subset (h : HasCompactFormSupport ω)
    {m : ℕ} {η : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F}
    (hη : formSupport η ⊆ formSupport ω) : HasCompactFormSupport η :=
  h.of_isClosed_subset (isClosed_formSupport η) hη

theorem formSupport_add_subset (ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formSupport (fun x => ω x + ω' x) ⊆ formSupport ω ∪ formSupport ω' := by
  refine (formSupport_subset_iff ((isClosed_formSupport ω).union (isClosed_formSupport ω'))).2 ?_
  intro x hx
  rw [mem_union, not_or] at hx
  rw [eq_zero_of_notMem_formSupport hx.1, eq_zero_of_notMem_formSupport hx.2, add_zero]

theorem formSupport_smul_subset {R : Type*} [Monoid R] [DistribMulAction R F]
    [ContinuousConstSMul R F] [SMulCommClass ℝ R F] (χ : M → R)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formSupport (fun x => χ x • ω x) ⊆ formSupport ω := by
  refine (formSupport_subset_iff (isClosed_formSupport ω)).2 fun x hx => ?_
  rw [eq_zero_of_notMem_formSupport hx, smul_zero]

theorem formSupport_neg (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formSupport (fun x => -ω x) = formSupport ω := by
  simp only [formSupport, ne_eq, neg_eq_zero]
