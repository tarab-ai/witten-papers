/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.BoundedHomotopy
import Geomlib.Hodge.ProductDeriv

/-!
# Operators on one factor of a product of manifolds

Bounded operators on the `L²` forms on `M` act on the values of the components of a form on `N × M`.
So a bounded chain map on `M` gives a bounded chain map on `N × M`, and a bounded homotopy on `M`
gives a bounded homotopy on `N × M`, with the same constants, for every manifold `N`. In general
these operators map forms on `O × B` to forms on `O × A` with a smaller set `A`; then there is loss
of domain in the second factor and none in the first one.

## Main definitions

* `LpForm.ofComponents`: the operator with given components.
* `LpForm.prodMap n hg hν hμ hμ' S`: the operator `1 ⊗ S`.
* `LpForm.prodHomotopy n hg hν hμ hμ' T`: the operator `(-1) ^ q (1 ⊗ T)`; the sign makes it
  anticommute with the derivative on `N`.

## Main results

* `LpForm.norm_prodMap_le`, `LpForm.norm_prodHomotopy_le`: the norms.
* `LpForm.mhasWeakExtDeriv_prodMap`: `1 ⊗ S` is a chain map if `S` is one.
* `LpForm.mhasWeakExtDeriv_prodHomotopy`: **if `T d + d T = S` on `M`, then
  `𝐓 d + d 𝐓 = 1 ⊗ S` on `N × M`.** In degree 0 this is `LpForm.prodHomotopy_zero`.
* `LpForm.mhasWeakExtDeriv_mapValues_component`: if `C` vanishes on the exact forms on `M`, then
  `u ↦ C u^{q,p}` is a chain map to the forms on `N`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] {n p q : ℕ} {O : Set N} {B A : Set M}
  [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [FiniteDimensional ℝ E'] [MeasurableSpace N] [BorelSpace N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N]
  [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]
  [InnerProductSpace ℝ F]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle (E' × E) (fun z : N × M => TangentSpace (J.prod I) z)]
  [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {ν : Measure N} {μ μ' : Measure M}
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace E] [BorelSpace E]

namespace LpForm

/-- **A form with values in a Hilbert space is determined by its slices.** -/
theorem slice_injective (hμ : IsLocallyHaarOn I B μ) {θ θ' : LpForm I F n 2 μ}
    (h : slice 𝕜 θ = slice 𝕜 θ') : θ = θ' := by
  refine sub_eq_zero.1 (eq_zero_of_formMoment (𝕜 := 𝕜) hμ fun e he φ hφ a f => ?_)
  have h1 : slice 𝕜 (θ - θ') f = 0 := by
    refine (map_sub (mapValues (innerSL 𝕜 f)) θ θ').trans (sub_eq_zero.2 ?_)
    exact congrArg (fun S : F →ₗ⋆[𝕜] LpForm I 𝕜 n 2 μ => S f) h
  have h2 : ∀ᵐ x ∂μ, ∀ v, ⟪f, (θ - θ' : LpForm I F n 2 μ) x v⟫_𝕜 = 0 := by
    filter_upwards [coeFn_slice (𝕜 := 𝕜) (θ - θ') f,
      coeFn_zero (I := I) (F := 𝕜) (n := n) (p := 2) (μ := μ)] with x h3 h4 v
    rw [← h3, h1, h4]
    rfl
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(hμ.ae_chart_iff he).1 (h2.mono fun _ hx _ => hx)] with y hy
  by_cases h0 : φ y = 0
  · simp only [h0, zero_smul, Pi.zero_apply]
  · rw [formInChart_apply, hy (hφ.tsupport_subset (subset_tsupport _ h0)), smul_zero, Pi.zero_apply]

/-! ### The form with given components -/

section ofComponents

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

variable (n) in
/-- **The operator with given components**: `L q p` is the component of bidegree `(q, p)`, for
`q + p = n`. -/
noncomputable def ofComponents (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) (L : ∀ q p, X →L[𝕜] LpForm J (LpForm I F p 2 μ) q 2 ν) :
    X →L[𝕜] LpForm (J.prod I) F n 2 (ν.prod μ) :=
  (prodEquiv F n 𝕜 hg hν hμ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (PiLp.continuousLinearEquiv 2 𝕜 fun x : Finset.antidiagonal n =>
      LpForm J (LpForm I F x.1.2 2 μ) x.1.1 2 ν).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun x : Finset.antidiagonal n => L x.1.1 x.1.2

variable {hg : IsProdMetric J N I M} {hν : IsLocallyHaarOn J O ν} {hμ : IsLocallyHaarOn I B μ}

theorem component_ofComponents (h : q + p = n)
    (L : ∀ q p, X →L[𝕜] LpForm J (LpForm I F p 2 μ) q 2 ν) (x : X) :
    component 𝕜 hg hν hμ q p (ofComponents n hg hν hμ L x) = L q p x := by
  rw [component_apply h]
  have h1 := (prodEquiv F n 𝕜 hg hν hμ).apply_symm_apply
    (WithLp.toLp 2 fun x' : Finset.antidiagonal n => L x'.1.1 x'.1.2 x)
  exact congrArg (fun v : PiLp 2 fun x : Finset.antidiagonal n =>
    LpForm J (LpForm I F x.1.2 2 μ) x.1.1 2 ν => v ⟨(q, p), Finset.mem_antidiagonal.2 h⟩) h1

variable (hg hν hμ) in
/-- The norm of a form is bounded by the norms of the components. -/
theorem norm_le_of_component {u : LpForm (J.prod I) F n 2 (ν.prod μ)} {a : ℝ} (ha : 0 ≤ a)
    (h : ∑ x ∈ Finset.antidiagonal n, ‖component 𝕜 hg hν hμ x.1 x.2 u‖ ^ 2 ≤ a ^ 2) : ‖u‖ ≤ a := by
  rw [← norm_sq_eq_sum_component] at h
  exact (sq_le_sq₀ (norm_nonneg _) ha).1 h

end ofComponents

/-! ### Operators of degree `0` and `-1` on `M` -/

section operators

variable {hg : IsProdMetric J N I M} {hν : IsLocallyHaarOn J O ν} {hμ : IsLocallyHaarOn I B μ}
  {hμ' : IsLocallyHaarOn I A μ'}

variable (n) in
/-- **The operator `1 ⊗ S`** on the forms on `N × M`, for operators `S p` on the forms of degree `p`
on `M`. It acts on the values of the components. -/
noncomputable def prodMap (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) (hμ' : IsLocallyHaarOn I A μ')
    (S : ∀ p, LpForm I F p 2 μ →L[𝕜] LpForm I F p 2 μ') :
    LpForm (J.prod I) F n 2 (ν.prod μ) →L[𝕜] LpForm (J.prod I) F n 2 (ν.prod μ') :=
  ofComponents n hg hν hμ' fun q p => mapValues (S p) ∘L component 𝕜 hg hν hμ q p

variable (n) in
/-- **The operator `(-1) ^ q (1 ⊗ T)`** on the forms on `N × M`, for operators `T p` of degree `-1`
on the forms on `M`. -/
noncomputable def prodHomotopy (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) (hμ' : IsLocallyHaarOn I A μ')
    (T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ') :
    LpForm (J.prod I) F (n + 1) 2 (ν.prod μ) →L[𝕜] LpForm (J.prod I) F n 2 (ν.prod μ') :=
  ofComponents n hg hν hμ' fun q p =>
    (-1 : 𝕜) ^ q • mapValues (T p) ∘L component 𝕜 hg hν hμ q (p + 1)

theorem component_prodMap (S : ∀ p, LpForm I F p 2 μ →L[𝕜] LpForm I F p 2 μ')
    (u : LpForm (J.prod I) F n 2 (ν.prod μ)) (q p : ℕ) :
    component 𝕜 hg hν hμ' q p (prodMap n hg hν hμ hμ' S u) =
      mapValues (S p) (component 𝕜 hg hν hμ q p u) := by
  by_cases h : q + p = n
  · rw [prodMap, component_ofComponents h]
    rfl
  · rw [component_of_ne h, component_of_ne h, map_zero]

theorem component_prodHomotopy (T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ')
    (u : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)) (q p : ℕ) :
    component 𝕜 hg hν hμ' q p (prodHomotopy n hg hν hμ hμ' T u) =
      (-1 : 𝕜) ^ q • mapValues (T p) (component 𝕜 hg hν hμ q (p + 1) u) := by
  by_cases h : q + p = n
  · rw [prodHomotopy, component_ofComponents h]
    rfl
  · rw [component_of_ne h, component_of_ne (by lia), map_zero, smul_zero]

/-- The sum over the components of degree at least 1 in `M`. -/
private theorem sum_component_succ_le (u : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)) :
    ∑ x ∈ Finset.antidiagonal n, ‖component 𝕜 hg hν hμ x.1 (x.2 + 1) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_sum_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ) u,
    Finset.Nat.sum_antidiagonal_succ' (f := fun x => ‖component 𝕜 hg hν hμ x.1 x.2 u‖ ^ 2)]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The bound of `1 ⊗ S` is the bound of `S`. There is no factor for the number of components, since
the components are orthogonal. -/
theorem norm_prodMap_le (S : ∀ p, LpForm I F p 2 μ →L[𝕜] LpForm I F p 2 μ') {a : ℝ} (ha : 0 ≤ a)
    (hS : ∀ p ≤ n, ‖S p‖ ≤ a) : ‖prodMap n hg hν hμ hμ' S‖ ≤ a := by
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun u => norm_le_of_component hg hν hμ' (𝕜 := 𝕜)
    (by positivity) ?_
  rw [mul_pow, norm_sq_eq_sum_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ) u,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [component_prodMap, ← mul_pow]
  gcongr
  exact (norm_mapValues_le _ _).trans (by
    gcongr
    exact hS _ ((Finset.mem_antidiagonal.1 hx).symm ▸ Nat.le_add_left _ _))

/-- **The bound of the homotopy on `N × M`** is the bound of the homotopy on `M`. -/
theorem norm_prodHomotopy_le (T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ') {a : ℝ}
    (ha : 0 ≤ a) (hT : ∀ p ≤ n, ‖T p‖ ≤ a) : ‖prodHomotopy n hg hν hμ hμ' T‖ ≤ a := by
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun u => norm_le_of_component hg hν hμ' (𝕜 := 𝕜)
    (by positivity) ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_component_succ_le (𝕜 := 𝕜) (hg := hg)
    (hν := hν) (hμ := hμ) u) (sq_nonneg a))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [component_prodHomotopy, ← mul_pow, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  gcongr
  exact (norm_mapValues_le _ _).trans (by
    gcongr
    exact hT _ ((Finset.mem_antidiagonal.1 hx).symm ▸ Nat.le_add_left _ _))

/-! ### Chain maps and homotopies -/

variable (hg hν hμ hμ') in
/-- **A bounded chain map on `M` gives a chain map on `N × M`.** -/
theorem mhasWeakExtDeriv_prodMap {S : ∀ p, LpForm I F p 2 μ →L[𝕜] LpForm I F p 2 μ'}
    (hS : ∀ p (u : LpForm I F p 2 μ) (v : LpForm I F (p + 1) 2 μ), MHasWeakExtDeriv I B u v →
      MHasWeakExtDeriv I A (S p u) (S (p + 1) v))
    {u : LpForm (J.prod I) F n 2 (ν.prod μ)} {v : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)}
    (huv : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v) :
    MHasWeakExtDeriv (J.prod I) (O ×ˢ A) (prodMap n hg hν hμ hμ' S u)
      (prodMap (n + 1) hg hν hμ hμ' S v) := by
  have h1 {n : ℕ} (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
      (fun q p => slice 𝕜 (component 𝕜 hg hν hμ' q p (prodMap n hg hν hμ hμ' S u))) =
        sliceMap S fun q p => slice 𝕜 (component 𝕜 hg hν hμ q p u) := by
    funext q p
    refine LinearMap.ext fun w => ?_
    rw [component_prodMap, slice_mapValues]
    rfl
  rw [mhasWeakExtDeriv_prod_iff (𝕜 := 𝕜) hg hν hμ', h1, h1]
  exact ((mhasWeakExtDeriv_prod_iff (𝕜 := 𝕜) hg hν hμ u v).1 huv).map fun p u hu =>
    (mem_weakGraph_iff hμ').2 (hS p _ _ ((mem_weakGraph_iff hμ).1 hu))

variable (hg hν hμ hμ') in
/-- **A bounded homotopy on `M` gives a bounded homotopy on `N × M`**, for every manifold `N`: if
`T d + d T = S` on `M` and `d u = v` on `O × B`, then `d (𝐓 u) = (1 ⊗ S) u - 𝐓 v` on `O × A`. -/
theorem mhasWeakExtDeriv_prodHomotopy {T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ'}
    {S : ∀ p, LpForm I F p 2 μ →L[𝕜] LpForm I F p 2 μ'}
    (h : IsHomotopy (fun p => weakGraph I F p 2 μ B 𝕜) (fun p => weakGraph I F p 2 μ' A 𝕜) T S)
    {u : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)} {v : LpForm (J.prod I) F (n + 2) 2 (ν.prod μ)}
    (huv : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v) :
    MHasWeakExtDeriv (J.prod I) (O ×ˢ A) (prodHomotopy n hg hν hμ hμ' T u)
      (prodMap (n + 1) hg hν hμ hμ' S u - prodHomotopy (n + 1) hg hν hμ hμ' T v :
        LpForm (J.prod I) F (n + 1) 2 (ν.prod μ')) := by
  rw [mhasWeakExtDeriv_prod_iff (𝕜 := 𝕜) hg hν hμ']
  simp only [map_sub, component_prodHomotopy, component_prodMap]
  exact isTotalDeriv_homotopy ((mhasWeakExtDeriv_prod_iff (𝕜 := 𝕜) hg hν hμ u v).1 huv) h

variable (hg hν hμ hμ') in
/-- The same in degree 0: `𝐓 v = (1 ⊗ S) u`. -/
theorem prodHomotopy_zero {T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ'}
    {S : ∀ p, LpForm I F p 2 μ →L[𝕜] LpForm I F p 2 μ'}
    (h : IsHomotopy (fun p => weakGraph I F p 2 μ B 𝕜) (fun p => weakGraph I F p 2 μ' A 𝕜) T S)
    {u : LpForm (J.prod I) F 0 2 (ν.prod μ)} {v : LpForm (J.prod I) F 1 2 (ν.prod μ)}
    (huv : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v) :
    prodHomotopy 0 hg hν hμ hμ' T v = prodMap 0 hg hν hμ hμ' S u := by
  have h1 := (isTotalDeriv_homotopy
    ((mhasWeakExtDeriv_prod_iff (𝕜 := 𝕜) hg hν hμ u v).1 huv) h).zero
  refine ext_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ') fun q p hqp => ?_
  obtain ⟨rfl, rfl⟩ : q = 0 ∧ p = 0 := by lia
  rw [component_prodHomotopy, component_prodMap]
  refine (sub_eq_zero.1 (slice_injective (𝕜 := 𝕜) hν (h1.trans ?_))).symm
  exact LinearMap.ext fun w => (slice_zero w).symm

/-- **Maps that are zero on `d u`.** If `C (d u) = 0` on `M`, then `u ↦ C u^{q,p}` commutes with the
exterior derivative of `N`. In particular the forms `C u^{q,p}` on `N` are closed if `u` is closed,
and they are exact if `u` is exact. -/
theorem mhasWeakExtDeriv_mapValues_component {G : ℕ → Type*} [∀ p, NormedAddCommGroup (G p)]
    [∀ p, InnerProductSpace ℝ (G p)] [∀ p, InnerProductSpace 𝕜 (G p)]
    [∀ p, IsScalarTower ℝ 𝕜 (G p)] [∀ p, CompleteSpace (G p)]
    {C : ∀ p, LpForm I F p 2 μ →L[𝕜] G p}
    (hC : ∀ p (u : LpForm I F p 2 μ) (v : LpForm I F (p + 1) 2 μ),
      MHasWeakExtDeriv I B u v → C (p + 1) v = 0)
    {u : LpForm (J.prod I) F n 2 (ν.prod μ)} {v : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)}
    (huv : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v) (q p : ℕ) :
    MHasWeakExtDeriv J O (mapValues (C p) (component 𝕜 hg hν hμ q p u))
      (mapValues (C p) (component 𝕜 hg hν hμ (q + 1) p v)) := by
  rw [mhasWeakExtDeriv_iff_slice (𝕜 := 𝕜) hν]
  exact fun w => (mem_weakGraph_iff hν).1
    (slice_mapValues_mem ((mhasWeakExtDeriv_prod_iff (𝕜 := 𝕜) hg hν hμ u v).1 huv)
      (fun p u hu => hC p _ _ ((mem_weakGraph_iff hμ).1 hu)) q p w)

end operators

end LpForm
