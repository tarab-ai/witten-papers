/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.TotalComplex
import Geomlib.Manifold.L2.Moments
import Geomlib.Manifold.L2.Product
import Geomlib.Manifold.L2.Values

/-!
# The weak exterior derivative on a product of manifolds

An `L²` form `u` of degree `n` on `N × M` has components `u^{q,p}`, `q + p = n`; these are forms of
degree `q` on `N` with values in the `L²` forms of degree `p` on `M`. The equation `d u = v` on an
open set `O × B` is an equation between the components,

`v^{q,p} = d_N u^{q-1,p} + (-1)^q d_M u^{q,p-1}`.

The metrics are only continuous and nothing is assumed on the closed forms of `N` or `M`. The
derivative on `M` is an unbounded operator on the values, so the equation is tested with the slices
`⟨w, u^{q,p}⟩`, for the forms `w` in the domain of its adjoint. By `LpForm.adjoint_weakGraph_le` it
is enough to use the forms `w` that come from one test function in one chart of `M`. For these the
equation is the theorem of Fubini in a product of two charts.

## Main definition

* `LpForm.component 𝕜 hg hν hμ q p u`: the component `u^{q,p}`; it is zero if `q + p ≠ n`.

## Main results

* `LpForm.ext_component`, `LpForm.norm_sq_eq_sum_component`: the components determine the form, and
  `‖u‖² = ∑ ‖u^{q,p}‖²`.
* `LpForm.formMoment_prod`: the theorem of Fubini for moments.
* `LpForm.mhasWeakExtDeriv_prod_iff`: **`d u = v` on `O × B` if and only if the total differential
  of the components of `u` gives the components of `v`.**
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] {n p q : ℕ}
  {g : OpenPartialHomeomorph N E'} {e : OpenPartialHomeomorph M E} {O : Set N} {B : Set M}

omit [NormedSpace ℝ E'] [NormedSpace ℝ E] in
theorem chartSet_prod : chartSet (g.prod e) (O ×ˢ B) = chartSet g O ×ˢ chartSet e B := by
  ext z
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

variable [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The expression of a form in a product of charts, on the tuples `prodTuple h b a`. -/
theorem formInChart_prod_prodTuple [NormedSpace ℝ F] (hg : IsSmoothChart J g)
    (he : IsSmoothChart I e) (h : q + p = n)
    (ω : ∀ z : N × M, TangentSpace (J.prod I) z [⋀^Fin n]→L[ℝ] F) {z : E' × E}
    (hz : z ∈ (g.prod e).target) (b : Fin q → E') (a : Fin p → E) :
    formInChart (J.prod I) (g.prod e) ω z (prodTuple h b a) =
      formBidegree h ω (g.symm z.1) (e.symm z.2) (fun i => chartDerivSymm J g z.1 (b i))
        fun i => chartDerivSymm I e z.2 (a i) := by
  rw [formInChart_apply, formBidegree_apply]
  refine congrArg (ω (g.symm z.1, e.symm z.2)) (funext fun l => ?_)
  rw [hg.chartDerivSymm_prod he hz, prodTuple]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (Fin.cast h.symm l)
  · rw [Fin.append_left, Fin.append_left]
    exact Prod.ext rfl (map_zero _)
  · rw [Fin.append_right, Fin.append_right]
    exact Prod.ext (map_zero _) rfl

/-- The integral over `M` for a fixed point of `N`. -/
private theorem integral_prodTuple [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ F] {𝕜 : Type*} [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] {μ : Measure M} (hμ : IsLocallyHaarOn I B μ) (hg' : IsSmoothChart J g)
    (he : IsSmoothChart I e) (h : q + p = n)
    (ω : ∀ z : N × M, TangentSpace (J.prod I) z [⋀^Fin n]→L[ℝ] F) {φ : E → ℝ}
    (hφ : IsTestFunction (chartSet e B) φ) {y : E'} (hy : y ∈ g.target) (b : Fin q → E')
    (a : Fin p → E) (f : F) {Z : ∀ x : M, TangentSpace I x [⋀^Fin p]→L[ℝ] F}
    (hZ : ∀ᵐ m ∂μ, Z m = formBidegree h ω (g.symm y) m fun i => chartDerivSymm J g y (b i))
    (r : ℝ) : ∫ x, (r * φ x) • ⟪f, formInChart (J.prod I) (g.prod e) ω (y, x)
      (prodTuple h b a)⟫_𝕜 ∂(Measure.addHaar : Measure E) =
        r • formMoment 𝕜 Measure.addHaar φ a f (formInChart I e Z) := by
  rw [formMoment, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [(hμ.ae_chart_iff he).1 (hZ.mono fun _ hx _ => hx)] with x h5
  by_cases hx0 : φ x = 0
  · simp only [hx0, mul_zero, zero_smul, smul_zero]
  have hx : x ∈ chartSet e B := hφ.tsupport_subset (subset_tsupport _ hx0)
  rw [formInChart_prod_prodTuple hg' he h ω ⟨hy, hx.1⟩, formInChart_apply, h5 hx, mul_smul]

variable [FiniteDimensional ℝ E'] [MeasurableSpace N] [BorelSpace N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N]
  [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]
  [InnerProductSpace ℝ F]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle (E' × E) (fun z : N × M => TangentSpace (J.prod I) z)]
  [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {ν : Measure N} {μ : Measure M}
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace E] [BorelSpace E]

namespace LpForm

/-! ### The components -/

variable (𝕜) in
/-- **The component of bidegree `(q, p)`** of an `L²` form on `N × M`, as a form on `N` with values
in the `L²` forms on `M`. It is zero if `q + p` is not the degree of the form. -/
noncomputable def component (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) (q p : ℕ) :
    LpForm (J.prod I) F n 2 (ν.prod μ) →L[𝕜] LpForm J (LpForm I F p 2 μ) q 2 ν :=
  if h : (q, p) ∈ Finset.antidiagonal n then
    PiLp.proj 2 (fun x : Finset.antidiagonal n => LpForm J (LpForm I F x.1.2 2 μ) x.1.1 2 ν)
      ⟨(q, p), h⟩ ∘L (prodEquiv F n 𝕜 hg hν hμ).toContinuousLinearEquiv.toContinuousLinearMap
  else 0

variable {hg : IsProdMetric J N I M} {hν : IsLocallyHaarOn J O ν} {hμ : IsLocallyHaarOn I B μ}

theorem component_apply (h : q + p = n) (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    component 𝕜 hg hν hμ q p u =
      prodEquiv F n 𝕜 hg hν hμ u ⟨(q, p), Finset.mem_antidiagonal.2 h⟩ := by
  rw [component, dite_eq_left (Finset.mem_antidiagonal.2 h)]
  rfl

theorem component_of_ne (h : q + p ≠ n) (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    component 𝕜 hg hν hμ q p u = 0 := by
  rw [component, dite_eq_right fun h' => h (Finset.mem_antidiagonal.1 h')]
  rfl

theorem coeFn_component (h : q + p = n) (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    ∀ᵐ y ∂ν, ∀ b : Fin q → TangentSpace J y, ∀ᵐ m ∂μ,
      (component 𝕜 hg hν hμ q p u y b : LpForm I F p 2 μ) m = formBidegree h u y m b := by
  rw [component_apply h]
  exact coeFn_prodEquiv hg hν hμ u ⟨(q, p), Finset.mem_antidiagonal.2 h⟩

/-- An `L²` form is determined by its components. -/
theorem ext_component {u v : LpForm (J.prod I) F n 2 (ν.prod μ)} (h : ∀ q p, q + p = n →
    component 𝕜 hg hν hμ q p u = component 𝕜 hg hν hμ q p v) : u = v := by
  refine (prodEquiv F n 𝕜 hg hν hμ).injective (PiLp.ext fun x => ?_)
  have h1 := h x.1.1 x.1.2 (Finset.mem_antidiagonal.1 x.2)
  rwa [component_apply (Finset.mem_antidiagonal.1 x.2),
    component_apply (Finset.mem_antidiagonal.1 x.2)] at h1

/-- **The components are orthogonal**: the square of the norm is the sum of the squares. -/
theorem norm_sq_eq_sum_component (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    ‖u‖ ^ 2 = ∑ x ∈ Finset.antidiagonal n, ‖component 𝕜 hg hν hμ x.1 x.2 u‖ ^ 2 := by
  rw [← (prodEquiv F n 𝕜 hg hν hμ).norm_map u, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_coe_sort (Finset.antidiagonal n)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [component_apply (Finset.mem_antidiagonal.1 x.2)]

theorem norm_component_le (u : LpForm (J.prod I) F n 2 (ν.prod μ)) (q p : ℕ) :
    ‖component 𝕜 hg hν hμ q p u‖ ≤ ‖u‖ := by
  by_cases h : q + p = n
  · rw [component_apply h, ← (prodEquiv F n 𝕜 hg hν hμ).norm_map u]
    exact PiLp.norm_apply_le _ _
  · rw [component_of_ne h, norm_zero]
    exact norm_nonneg _

/-! ### The moments of the components -/

omit [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [CompleteSpace F] in
/-- An `L²` form is locally integrable in a product of charts, for the product of two Haar
measures. -/
theorem locallyIntegrableOn_formInChart_prod (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) (hg' : IsSmoothChart J g) (he : IsSmoothChart I e)
    (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    LocallyIntegrableOn (formInChart (J.prod I) (g.prod e) u) (chartSet g O ×ˢ chartSet e B)
      ((Measure.addHaar : Measure E').prod (Measure.addHaar : Measure E)) := by
  have h1 := (u.memLpForm.locMemLpFormOn (O ×ˢ B)).locallyIntegrableOn_formInChart one_le_two
    (hν.prod hμ) (hg'.prod he)
  rw [chartSet_prod] at h1
  intro x hx
  obtain ⟨s, hs, hi⟩ := h1 x hx
  refine ⟨s, hs, ?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul ((Measure.addHaar : Measure E').prod
    (Measure.addHaar : Measure E)) Measure.addHaar, IntegrableOn, Measure.restrict_smul]
  exact Integrable.smul_measure hi ENNReal.coe_ne_top

/-- **The theorem of Fubini for moments.** Let the form `w` on `M` represent the moment for `φ`, `a`
and `f` in the chart `e`. The moment of `u` for the function `χ(s) φ(t)` and the tuple `(b, a)` in
the product of the charts is the moment of the scalar form `⟨w, u^{q,p}⟩` on `N`. -/
theorem formMoment_prod (hg' : IsSmoothChart J g) (he : IsSmoothChart I e) (h : q + p = n)
    (u : LpForm (J.prod I) F n 2 (ν.prod μ)) {χ : E' → ℝ} {φ : E → ℝ}
    (hχ : IsTestFunction (chartSet g O) χ) (hφ : IsTestFunction (chartSet e B) φ) (b : Fin q → E')
    (a : Fin p → E) (f : F) {w : LpForm I F p 2 μ} (hw : ∀ z : LpForm I F p 2 μ,
      ⟪w, z⟫_𝕜 = formMoment 𝕜 Measure.addHaar φ a f (formInChart I e z)) :
    formMoment 𝕜 ((Measure.addHaar : Measure E').prod (Measure.addHaar : Measure E))
        (fun z => χ z.1 * φ z.2) (prodTuple h b a) f (formInChart (J.prod I) (g.prod e) u) =
      formMoment 𝕜 Measure.addHaar χ b 1
        (formInChart J g (slice 𝕜 (component 𝕜 hg hν hμ q p u) w)) := by
  have h2 := hχ.prod hφ
  have h6 := integrable_formMoment (𝕜 := 𝕜) (locallyIntegrableOn_formInChart_prod hν hμ hg' he u)
    h2.contDiff.continuous h2.hasCompactSupport h2.tsupport_subset (prodTuple h b a) f
  have h3 : ∀ᵐ y ∂(Measure.addHaar : Measure E'), y ∈ chartSet g O → ∀ v,
      slice 𝕜 (component 𝕜 hg hν hμ q p u) w (g.symm y) v =
        ⟪w, component 𝕜 hg hν hμ q p u (g.symm y) v⟫_𝕜 :=
    (hν.ae_chart_iff hg').1 ((coeFn_slice _ w).mono fun _ hy _ => hy)
  have h4 : ∀ᵐ y ∂(Measure.addHaar : Measure E'), y ∈ chartSet g O → ∀ v, ∀ᵐ m ∂μ,
      (component 𝕜 hg hν hμ q p u (g.symm y) v : LpForm I F p 2 μ) m =
        formBidegree h u (g.symm y) m v :=
    (hν.ae_chart_iff hg').1 ((coeFn_component h u).mono fun _ hy _ => hy)
  refine (integral_prod _ h6).trans (integral_congr_ae ?_)
  filter_upwards [h3, h4] with y h3 h4
  by_cases hy0 : χ y = 0
  · simp only [hy0, zero_mul, zero_smul, integral_zero]
  have hy : y ∈ chartSet g O := hχ.tsupport_subset (subset_tsupport _ hy0)
  refine (integral_prodTuple hμ hg' he h u hφ hy.1 b a f (h4 hy _) (χ y)).trans
    (congrArg (fun c : 𝕜 => χ y • c) ?_)
  rw [formInChart_apply, h3 hy, RCLike.inner_apply, map_one, mul_one]
  exact (hw _).symm

/-- The part of the moment of `d(χφ) ∧ u` with the derivatives of `χ`. -/
theorem integral_oneWedge_left_component (hg' : IsSmoothChart J g) (he : IsSmoothChart I e)
    (h : q + p = n) (u : LpForm (J.prod I) F n 2 (ν.prod μ)) {χ : E' → ℝ} {φ : E → ℝ}
    (hχ : IsTestFunction (chartSet g O) χ) (hφ : IsTestFunction (chartSet e B) φ)
    (h' : q + 1 + p = n + 1) (b : Fin (q + 1) → E') (a : Fin p → E) (f : F)
    {w : LpForm I F p 2 μ} (hw : ∀ z : LpForm I F p 2 μ,
      ⟪w, z⟫_𝕜 = formMoment 𝕜 Measure.addHaar φ a f (formInChart I e z)) :
    ∫ z, ⟪f, oneWedge (φ z.2 • (fderiv ℝ χ z.1 ∘L ContinuousLinearMap.fst ℝ E' E))
        (formInChart (J.prod I) (g.prod e) u z) (prodTuple h' b a)⟫_𝕜
          ∂((Measure.addHaar : Measure E').prod (Measure.addHaar : Measure E)) =
      ∑ i : Fin (q + 1), (-1 : 𝕜) ^ (i : ℕ) * formMoment 𝕜 Measure.addHaar
        (fun y => fderiv ℝ χ y (b i)) (i.removeNth b) 1
          (formInChart J g (slice 𝕜 (component 𝕜 hg hν hμ q p u) w)) := by
  rw [integral_inner_oneWedge_left (locallyIntegrableOn_formInChart_prod hν hμ hg' he u) hχ hφ h' h]
  exact Finset.sum_congr rfl fun i _ => congrArg _
    (formMoment_prod hg' he h u (hχ.fderiv_apply (b i)) hφ _ a f hw)

/-- The part of the moment of `d(χφ) ∧ u` with the derivatives of `φ`. -/
theorem integral_oneWedge_right_component (hg' : IsSmoothChart J g) (he : IsSmoothChart I e)
    (h : q + p = n) (u : LpForm (J.prod I) F n 2 (ν.prod μ)) {χ : E' → ℝ} {φ : E → ℝ}
    (hχ : IsTestFunction (chartSet g O) χ) (hφ : IsTestFunction (chartSet e B) φ)
    (h' : q + (p + 1) = n + 1) (b : Fin q → E') (a : Fin (p + 1) → E) (f : F)
    {w : LpForm I F p 2 μ} (hw : ∀ z : LpForm I F p 2 μ, ⟪w, z⟫_𝕜 =
      -∑ i : Fin (p + 1), (-1 : 𝕜) ^ (i : ℕ) * formMoment 𝕜 Measure.addHaar
        (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) f (formInChart I e z)) :
    ∫ z, ⟪f, oneWedge (χ z.1 • (fderiv ℝ φ z.2 ∘L ContinuousLinearMap.snd ℝ E' E))
        (formInChart (J.prod I) (g.prod e) u z) (prodTuple h' b a)⟫_𝕜
          ∂((Measure.addHaar : Measure E').prod (Measure.addHaar : Measure E)) =
      -((-1 : 𝕜) ^ q * formMoment 𝕜 Measure.addHaar χ b 1
          (formInChart J g (slice 𝕜 (component 𝕜 hg hν hμ q p u) w))) := by
  have h1 (i : Fin (p + 1)) := exists_inner_eq_formMoment (𝕜 := 𝕜) hμ he
    (hφ.fderiv_apply (a i)).contDiff.continuous (hφ.fderiv_apply (a i)).hasCompactSupport
    (hφ.fderiv_apply (a i)).tsupport_subset (i.removeNth a) f
  choose w' hw' using h1
  have h2 : w = -∑ i : Fin (p + 1), (-1 : 𝕜) ^ (i : ℕ) • w' i := by
    refine ext_inner_right 𝕜 fun z => ?_
    rw [hw, inner_neg_left, sum_inner]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [inner_smul_left, hw', map_pow, map_neg, map_one]
  obtain ⟨m, hm⟩ := exists_inner_eq_formMoment (𝕜 := 𝕜) hν hg' hχ.contDiff.continuous
    hχ.hasCompactSupport hχ.tsupport_subset b (1 : 𝕜)
  rw [integral_inner_oneWedge_right (locallyIntegrableOn_formInChart_prod hν hμ hg' he u) hχ hφ h'
    h, ← hm, h2, map_neg, map_sum, inner_neg_right, mul_neg, neg_neg, inner_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smulₛₗ, inner_smul_right, map_pow, map_neg, map_one, hm]
  exact congrArg _ (formMoment_prod hg' he h u hχ (hφ.fderiv_apply (a i)) b _ f (hw' i))

/-! ### The weak exterior derivative is the total differential -/

variable (𝕜) in
/-- The weak equation `d u = v` for a function `χ(s) φ(t)` in a product of charts and for the tuple
`(b, a)` of vectors. -/
private def TestEq (u : LpForm (J.prod I) F n 2 (ν.prod μ))
    (v : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)) (g : OpenPartialHomeomorph N E')
    (e : OpenPartialHomeomorph M E) (χ : E' → ℝ) (φ : E → ℝ) (h : q + p = n + 1) (b : Fin q → E')
    (a : Fin p → E) (f : F) : Prop :=
  formMoment 𝕜 ((Measure.addHaar : Measure E').prod (Measure.addHaar : Measure E))
      (fun z => χ z.1 * φ z.2) (prodTuple h b a) f (formInChart (J.prod I) (g.prod e) v) =
    -(∫ z, ⟪f, oneWedge (φ z.2 • (fderiv ℝ χ z.1 ∘L ContinuousLinearMap.fst ℝ E' E))
        (formInChart (J.prod I) (g.prod e) u z) (prodTuple h b a)⟫_𝕜
          ∂((Measure.addHaar : Measure E').prod (Measure.addHaar : Measure E)) +
      ∫ z, ⟪f, oneWedge (χ z.1 • (fderiv ℝ φ z.2 ∘L ContinuousLinearMap.snd ℝ E' E))
        (formInChart (J.prod I) (g.prod e) u z) (prodTuple h b a)⟫_𝕜
          ∂((Measure.addHaar : Measure E').prod (Measure.addHaar : Measure E)))

omit [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The weak exterior derivative in a product of charts. -/
private theorem hasWeakExtDeriv_chart_prod_iff (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) (hg' : IsSmoothChart J g) (he : IsSmoothChart I e)
    (u : LpForm (J.prod I) F n 2 (ν.prod μ)) (v : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)) :
    HasWeakExtDeriv (chartSet (g.prod e) (O ×ˢ B)) (formInChart (J.prod I) (g.prod e) u)
      (formInChart (J.prod I) (g.prod e) v) Measure.addHaar ↔
    ∀ χ φ, IsTestFunction (chartSet g O) χ → IsTestFunction (chartSet e B) φ →
      ∀ q p (h : q + p = n + 1) (b : Fin q → E') (a : Fin p → E) (f : F),
        TestEq 𝕜 u v g e χ φ h b a f := by
  have h1 := locallyIntegrableOn_formInChart_prod hν hμ hg' he u
  have h2 := hasWeakExtDeriv_iff_prod (𝕜 := 𝕜) (isOpen_chartSet g hν.isOpen)
    (isOpen_chartSet e hμ.isOpen) h1 (locallyIntegrableOn_formInChart_prod hν hμ hg' he v)
  rw [chartSet_prod]
  refine ⟨fun h χ φ hχ hφ q p hqp b a f => ?_, fun h => (h2.2 ?_).change_haar _⟩
  · rw [TestEq, ← integral_inner_oneWedge_fderiv_mul h1 hχ hφ]
    exact h2.1 (h.change_haar _) χ φ hχ hφ q p hqp b a f
  · intro χ φ hχ hφ q p hqp b a f
    rw [integral_inner_oneWedge_fderiv_mul h1 hχ hφ]
    exact h χ φ hχ hφ q p hqp b a f

section cases

variable {u : LpForm (J.prod I) F n 2 (ν.prod μ)} {v : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)}
  {χ : E' → ℝ} {φ : E → ℝ} {f : F}

variable (hg hν hμ) in
/-- The equation in degree `(0, p + 1)`, for a test pair `(w, w')`. -/
private theorem testEq_bottom_iff (hg' : IsSmoothChart J g) (he : IsSmoothChart I e)
    (hχ : IsTestFunction (chartSet g O) χ) (hφ : IsTestFunction (chartSet e B) φ) (hp : 0 + p = n)
    (h : 0 + (p + 1) = n + 1) (b : Fin 0 → E') {a : Fin (p + 1) → E}
    {w : LpForm I F (p + 1) 2 μ} {w' : LpForm I F p 2 μ} (hw : ∀ z : LpForm I F (p + 1) 2 μ,
      ⟪w, z⟫_𝕜 = formMoment 𝕜 Measure.addHaar φ a f (formInChart I e z))
    (hw' : ∀ z : LpForm I F p 2 μ, ⟪w', z⟫_𝕜 =
      -∑ i : Fin (p + 1), (-1 : 𝕜) ^ (i : ℕ) * formMoment 𝕜 Measure.addHaar
        (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) f (formInChart I e z)) :
    TestEq 𝕜 u v g e χ φ h b a f ↔ formMoment 𝕜 Measure.addHaar χ b 1
        (formInChart J g (slice 𝕜 (component 𝕜 hg hν hμ 0 (p + 1) v) w)) =
      formMoment 𝕜 Measure.addHaar χ b 1
        (formInChart J g (slice 𝕜 (component 𝕜 hg hν hμ 0 p u) w')) := by
  rw [TestEq, formMoment_prod (hg := hg) (hν := hν) (hμ := hμ) hg' he h v hχ hφ b a f hw,
    integral_inner_oneWedge_left_zero, zero_add,
    integral_oneWedge_right_component (hg := hg) (hν := hν) (hμ := hμ) hg' he hp u hχ hφ h b a
      f hw', neg_neg, pow_zero, one_mul]

variable (hg hν hμ) in
/-- The equation in degree `(q + 1, 0)`, for a form `w` that represents a moment. -/
private theorem testEq_left_iff (hg' : IsSmoothChart J g) (he : IsSmoothChart I e)
    (hχ : IsTestFunction (chartSet g O) χ) (hφ : IsTestFunction (chartSet e B) φ) (hq : q + 0 = n)
    (h : q + 1 + 0 = n + 1) (b : Fin (q + 1) → E') {a : Fin 0 → E} {w : LpForm I F 0 2 μ}
    (hw : ∀ z : LpForm I F 0 2 μ,
      ⟪w, z⟫_𝕜 = formMoment 𝕜 Measure.addHaar φ a f (formInChart I e z)) :
    TestEq 𝕜 u v g e χ φ h b a f ↔ formMoment 𝕜 Measure.addHaar χ b 1
        (formInChart J g (slice 𝕜 (component 𝕜 hg hν hμ (q + 1) 0 v) w)) =
      -∑ i : Fin (q + 1), (-1 : 𝕜) ^ (i : ℕ) * formMoment 𝕜 Measure.addHaar
        (fun y => fderiv ℝ χ y (b i)) (i.removeNth b) 1
          (formInChart J g (slice 𝕜 (component 𝕜 hg hν hμ q 0 u) w)) := by
  rw [TestEq, formMoment_prod (hg := hg) (hν := hν) (hμ := hμ) hg' he h v hχ hφ b a f hw,
    integral_inner_oneWedge_right_zero, add_zero,
    integral_oneWedge_left_component (hg := hg) (hν := hν) (hμ := hμ) hg' he hq u hχ hφ h b a f hw]

variable (hg hν hμ) in
/-- The equation in degree `(q + 1, p + 1)`, for a test pair `(w, w')`. -/
private theorem testEq_succ_iff (hg' : IsSmoothChart J g) (he : IsSmoothChart I e)
    (hχ : IsTestFunction (chartSet g O) χ) (hφ : IsTestFunction (chartSet e B) φ)
    (hq : q + (p + 1) = n) (hp : q + 1 + p = n) (h : q + 1 + (p + 1) = n + 1) (b : Fin (q + 1) → E')
    {a : Fin (p + 1) → E} {w : LpForm I F (p + 1) 2 μ} {w' : LpForm I F p 2 μ}
    (hw : ∀ z : LpForm I F (p + 1) 2 μ,
      ⟪w, z⟫_𝕜 = formMoment 𝕜 Measure.addHaar φ a f (formInChart I e z))
    (hw' : ∀ z : LpForm I F p 2 μ, ⟪w', z⟫_𝕜 =
      -∑ i : Fin (p + 1), (-1 : 𝕜) ^ (i : ℕ) * formMoment 𝕜 Measure.addHaar
        (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) f (formInChart I e z)) :
    TestEq 𝕜 u v g e χ φ h b a f ↔ formMoment 𝕜 Measure.addHaar χ b 1
        (formInChart J g (slice 𝕜 (component 𝕜 hg hν hμ (q + 1) (p + 1) v) w -
          (-1 : 𝕜) ^ (q + 1) • slice 𝕜 (component 𝕜 hg hν hμ (q + 1) p u) w' :
            LpForm J 𝕜 (q + 1) 2 ν)) =
      -∑ i : Fin (q + 1), (-1 : 𝕜) ^ (i : ℕ) * formMoment 𝕜 Measure.addHaar
        (fun y => fderiv ℝ χ y (b i)) (i.removeNth b) 1
          (formInChart J g (slice 𝕜 (component 𝕜 hg hν hμ q (p + 1) u) w)) := by
  rw [TestEq, formMoment_sub_smul hν hg' hχ,
    formMoment_prod (hg := hg) (hν := hν) (hμ := hμ) hg' he h v hχ hφ b a f hw,
    integral_oneWedge_left_component (hg := hg) (hν := hν) (hμ := hμ) hg' he hq u hχ hφ h b a f hw,
    integral_oneWedge_right_component (hg := hg) (hν := hν) (hμ := hμ) hg' he hp u hχ hφ h b a
      f hw']
  constructor <;> intro h1 <;> linear_combination h1

end cases

omit [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] in
theorem slice_zero (w : F) : slice 𝕜 (0 : LpForm I F n 2 μ) w = 0 :=
  map_zero (mapValues (innerSL 𝕜 w))

section main

variable {u : LpForm (J.prod I) F n 2 (ν.prod μ)} {v : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)}

omit [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem MHasWeakExtDeriv.testEq (hν : IsLocallyHaarOn J O ν) (hμ : IsLocallyHaarOn I B μ)
    (huv : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v) (hg' : IsSmoothChart J g)
    (he : IsSmoothChart I e) {χ : E' → ℝ} {φ : E → ℝ} (hχ : IsTestFunction (chartSet g O) χ)
    (hφ : IsTestFunction (chartSet e B) φ) (h : q + p = n + 1) (b : Fin q → E') (a : Fin p → E)
    (f : F) : TestEq 𝕜 u v g e χ φ h b a f :=
  (hasWeakExtDeriv_chart_prod_iff hν hμ hg' he u v).1 (huv.inChart _ (hg'.prod he)) χ φ hχ hφ q p h
    b a f

variable (hg) in
private theorem MHasWeakExtDeriv.bottom (hν : IsLocallyHaarOn J O ν) (hμ : IsLocallyHaarOn I B μ)
    (huv : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v) (hp : 0 + p = n) {w : LpForm I F (p + 1) 2 μ}
    {w' : LpForm I F p 2 μ} (hw : (w, w') ∈ (weakGraph I F p 2 μ B 𝕜).adjoint) :
    slice 𝕜 (component 𝕜 hg hν hμ 0 (p + 1) v) w = slice 𝕜 (component 𝕜 hg hν hμ 0 p u) w' := by
  have h1 := mem_relation_of_forall_isTestPair hμ
    (D := (⊥ : Submodule 𝕜 (LpForm J 𝕜 0 2 ν × LpForm J 𝕜 0 2 ν))) isClosed_singleton
    (R := 0) (S := slice 𝕜 (component 𝕜 hg hν hμ 0 (p + 1) v))
    (T := slice 𝕜 (component 𝕜 hg hν hμ 0 p u)) continuous_const (continuous_slice _)
    (continuous_slice _) ?_ hw
  · exact sub_eq_zero.1 (congrArg Prod.snd ((Submodule.mem_bot 𝕜).1 h1))
  rintro w w' ⟨e, he, φ, hφ, a, f, h2, h3⟩
  refine (Submodule.mem_bot 𝕜).2 (Prod.ext rfl (sub_eq_zero.2 ?_))
  refine eq_of_formMoment_one hν fun g hg' χ hχ b => ?_
  exact (testEq_bottom_iff hg hν hμ hg' he hχ hφ hp (by lia) b h2 h3).1
    (testEq hν hμ huv hg' he hχ hφ _ b a f)

variable (hg) in
private theorem MHasWeakExtDeriv.left (hν : IsLocallyHaarOn J O ν) (hμ : IsLocallyHaarOn I B μ)
    (huv : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v) (hq : q + 0 = n) (w : LpForm I F 0 2 μ) :
    (slice 𝕜 (component 𝕜 hg hν hμ q 0 u) w, slice 𝕜 (component 𝕜 hg hν hμ (q + 1) 0 v) w) ∈
      weakGraph J 𝕜 q 2 ν O 𝕜 := by
  refine mem_relation_of_forall_formMoment hμ (isClosed_weakGraph hν) (continuous_slice _)
    (continuous_slice _) (fun e he φ hφ a f w hw => ?_) w
  refine (mem_weakGraph_iff_formMoment_one hν).2 fun g hg' χ hχ b => ?_
  exact (testEq_left_iff hg hν hμ hg' he hχ hφ hq (by lia) b hw).1
    (testEq hν hμ huv hg' he hχ hφ _ b a f)

variable (hg) in
private theorem MHasWeakExtDeriv.succ (hν : IsLocallyHaarOn J O ν) (hμ : IsLocallyHaarOn I B μ)
    (huv : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v) (hq : q + (p + 1) = n)
    {w : LpForm I F (p + 1) 2 μ} {w' : LpForm I F p 2 μ}
    (hw : (w, w') ∈ (weakGraph I F p 2 μ B 𝕜).adjoint) :
    (slice 𝕜 (component 𝕜 hg hν hμ q (p + 1) u) w,
      slice 𝕜 (component 𝕜 hg hν hμ (q + 1) (p + 1) v) w -
        (-1 : 𝕜) ^ (q + 1) • slice 𝕜 (component 𝕜 hg hν hμ (q + 1) p u) w') ∈
      weakGraph J 𝕜 q 2 ν O 𝕜 := by
  refine mem_relation_of_forall_isTestPair hμ (isClosed_weakGraph hν)
    (T := (-1 : 𝕜) ^ (q + 1) • slice 𝕜 (component 𝕜 hg hν hμ (q + 1) p u)) (continuous_slice _)
    (continuous_slice _) ((continuous_slice _).const_smul _) ?_ hw
  rintro w w' ⟨e, he, φ, hφ, a, f, h2, h3⟩
  refine (mem_weakGraph_iff_formMoment_one hν).2 fun g hg' χ hχ b => ?_
  exact (testEq_succ_iff hg hν hμ hg' he hχ hφ hq (by lia) (by lia) b h2 h3).1
    (testEq hν hμ huv hg' he hχ hφ _ b a f)

variable (hg hν hμ) in
/-- **The weak exterior derivative on `N × M` is the total differential** of the components:
`d u = v` on `O × B` if and only if

`v^{q,p} = d_N u^{q-1,p} + (-1)^q d_M u^{q,p-1}` for all `q`, `p`,

where the equation is tested with the slices `⟨w, ⬝⟩`, for `w` in the domain of the adjoint of the
weak exterior derivative on `B`. -/
theorem mhasWeakExtDeriv_prod_iff (u : LpForm (J.prod I) F n 2 (ν.prod μ))
    (v : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)) : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v ↔
      IsTotalDeriv (fun q => weakGraph J 𝕜 q 2 ν O 𝕜) (fun p => weakGraph I F p 2 μ B 𝕜)
        (fun q p => slice 𝕜 (component 𝕜 hg hν hμ q p u))
        (fun q p => slice 𝕜 (component 𝕜 hg hν hμ q p v)) := by
  constructor
  · intro huv
    refine ⟨?_, fun p w hw => ?_, fun q w => ?_, fun q p w hw => ?_⟩
    · rw [component_of_ne (by lia)]
      exact LinearMap.ext slice_zero
    · by_cases h : 0 + p = n
      · exact MHasWeakExtDeriv.bottom hg hν hμ huv h hw
      · rw [component_of_ne h, component_of_ne (by lia), slice_zero, slice_zero]
    · by_cases h : q + 0 = n
      · exact MHasWeakExtDeriv.left hg hν hμ huv h w
      · simp only [component_of_ne h, component_of_ne (show q + 1 + 0 ≠ n + 1 by lia), slice_zero]
        exact Submodule.zero_mem _
    · by_cases h : q + (p + 1) = n
      · exact MHasWeakExtDeriv.succ hg hν hμ huv h hw
      · simp only [component_of_ne h, component_of_ne (show q + 1 + (p + 1) ≠ n + 1 by lia),
          component_of_ne (show q + 1 + p ≠ n by lia), slice_zero, smul_zero, sub_zero]
        exact Submodule.zero_mem _
  · intro huv
    refine .of_charts (hν.isOpen.prod hμ.isOpen) fun z hz => ?_
    have hg' := isSmoothChart_interiorChartAt (I := J) z.1
    have he := isSmoothChart_interiorChartAt (I := I) z.2
    refine ⟨(interiorChartAt J z.1).prod (interiorChartAt I z.2), hg'.prod he,
      ⟨mem_interiorChartAt_source (I := J) z.1, mem_interiorChartAt_source (I := I) z.2⟩, O ×ˢ B,
      hν.isOpen.prod hμ.isOpen, hz, ?_⟩
    refine (hasWeakExtDeriv_chart_prod_iff (𝕜 := 𝕜) hν hμ hg' he u v).2
      fun χ φ hχ hφ q p hqp b a f => ?_
    match q, p with
    | 0, 0 => exact absurd hqp (by lia)
    | 0, p + 1 =>
      obtain ⟨w, w', h2, h3⟩ := exists_isTestPair (𝕜 := 𝕜) hμ he hφ a f
      refine (testEq_bottom_iff hg hν hμ hg' he hχ hφ (by lia) hqp b h2 h3).2 ?_
      have h4 := huv.bottom p (w, w')
        (IsTestPair.mem_adjoint hμ ⟨_, he, φ, hφ, a, f, h2, h3⟩)
      exact congrArg (fun x : LpForm J 𝕜 0 2 ν => formMoment 𝕜 Measure.addHaar χ b 1
        (formInChart J (interiorChartAt J z.1) x)) h4
    | q + 1, 0 =>
      obtain ⟨w, hw⟩ := exists_inner_eq_formMoment (𝕜 := 𝕜) hμ he hφ.contDiff.continuous
        hφ.hasCompactSupport hφ.tsupport_subset a f
      exact (testEq_left_iff hg hν hμ hg' he hχ hφ (by lia) hqp b hw).2
        ((mem_weakGraph_iff_formMoment_one hν).1 (huv.left q w) _ hg' χ hχ b)
    | q + 1, p + 1 =>
      obtain ⟨w, w', h2, h3⟩ := exists_isTestPair (𝕜 := 𝕜) hμ he hφ a f
      exact (testEq_succ_iff hg hν hμ hg' he hχ hφ (by lia) (by lia) hqp b h2 h3).2
        ((mem_weakGraph_iff_formMoment_one hν).1 (huv.succ q p (w, w')
          (IsTestPair.mem_adjoint hμ ⟨_, he, φ, hφ, a, f, h2, h3⟩)) _ hg' χ hχ b)

end main

end LpForm
