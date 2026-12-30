/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.L2Cohomology
import Geomlib.Hodge.MiddleDegree
import Geomlib.Hodge.ProductHomotopy

/-!
# Künneth's theorem for `L²` forms

Let `T` be a bounded homotopy on `M` between the identity (or the restriction from `B` to a smaller
set `A`) and an operator `k ∘ C`, where the forms `k g` are closed and `C` vanishes on the exact
forms. Then a closed form `u` in `L²` on `O × B` is the sum of an exact form and of the form
`∑ κ ∧ k` with the closed forms `κ = C u^{q,p}` on `O`. The product `κ ∧ k` is defined here by its
components, since `κ` has values in the infinite-dimensional space `L²(M)`; for one form on `N` and
one form on `M` it is the wedge product of the pullbacks, see `ae_eq_of_formBidegree` and
`formBidegree_mwedge`.

Nothing is assumed about the range of `d` on `N`. This is important for the application to
incomplete manifolds, where it need not be closed.

## Main definitions

* `LpForm.prodForm hg hν hμ k κ n`: the form `∑ κ ∧ k` of degree `n`.
* `LpForm.kunnethMap`: the map `[u] ↦ [C u^{q,p}]`.

## Main results

* `LpForm.exists_primitive_prod`: **a closed form on `O × B` is exact on `O × A` up to `∑ κ ∧ k`**,
  with the norm of the primitive bounded by the norm of `T`. The coefficients `κ` are closed; if
  they are exact, then so is `∑ κ ∧ k` (`LpForm.prodForm_mem_l2Exact`).
* `LpForm.kunnethEquiv`: **Künneth's theorem for `L²` cohomology**, without loss of domain.
* `LpForm.nonempty_kunnethEquiv`, `LpForm.finrank_l2Cohomology_prod`: the case where `d` has closed
  range on `B`, with the harmonic forms on `B`; the dimension is `∑ b_q(O) b_p(B)`.
* `LpForm.exists_primitive_prod_le_max`: the best constant for primitives on a product is at most
  the larger one of the constants of the factors.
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

variable {hg : IsProdMetric J N I M} {hν : IsLocallyHaarOn J O ν} {hμ : IsLocallyHaarOn I B μ}

/-- The component of bidegree `(q, p)` is determined by its values almost everywhere. -/
theorem component_eq_of_ae (h : q + p = n) {u : LpForm (J.prod I) F n 2 (ν.prod μ)}
    {θ : LpForm J (LpForm I F p 2 μ) q 2 ν} (hθ : ∀ᵐ y ∂ν, ∀ b : Fin q → TangentSpace J y,
      ∀ᵐ m ∂μ, (θ y b : LpForm I F p 2 μ) m = formBidegree h u y m b) :
    component 𝕜 hg hν hμ q p u = θ := by
  refine ext ?_
  filter_upwards [hθ, coeFn_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ) h u] with y h1 h2
  ext1 b
  refine ext ?_
  filter_upwards [h1 b, h2 b] with m h3 h4
  rw [h3, h4]

/-! ### Restriction to a smaller domain -/

theorem component_ofMeasureLE (hμ' : IsLocallyHaarOn I A μ') (hle : μ' ≤ μ)
    (hle' : ν.prod μ' ≤ ν.prod μ) (u : LpForm (J.prod I) F n 2 (ν.prod μ)) (q p : ℕ) :
    component 𝕜 hg hν hμ' q p (ofMeasureLE 𝕜 hle' u) =
      mapValues (ofMeasureLE 𝕜 hle) (component 𝕜 hg hν hμ q p u) := by
  have := hν.sigmaFinite
  have := hμ'.sigmaFinite
  by_cases h : q + p = n
  · refine component_eq_of_ae h ?_
    filter_upwards [coeFn_mapValues (ofMeasureLE 𝕜 hle) (component 𝕜 hg hν hμ q p u),
      coeFn_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ) h u,
      Measure.ae_ae_of_ae_prod (coeFn_ofMeasureLE 𝕜 hle' u)] with y h1 h2 h3 b
    rw [h1]
    filter_upwards [coeFn_ofMeasureLE 𝕜 hle (component 𝕜 hg hν hμ q p u y b),
      ae_mono hle (h2 b), h3] with m h4 h5 h6
    refine (h4.trans h5).trans ?_
    ext1 a
    rw [formBidegree_apply, formBidegree_apply, h6]
  · rw [component_of_ne h, component_of_ne h, map_zero]

theorem prodMap_ofMeasureLE {hμ' : IsLocallyHaarOn I A μ'} (hle : μ' ≤ μ)
    (hle' : ν.prod μ' ≤ ν.prod μ) (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    prodMap n hg hν hμ hμ' (fun _ => ofMeasureLE 𝕜 hle) u = ofMeasureLE 𝕜 hle' u :=
  ext_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ') fun q p _ => by
    rw [component_prodMap, component_ofMeasureLE hμ' hle hle']

/-! ### Sums of products of forms -/

section prodForm

variable {G : ℕ → Type*} [∀ p, NormedAddCommGroup (G p)] [∀ p, InnerProductSpace ℝ (G p)]
  [∀ p, InnerProductSpace 𝕜 (G p)] [∀ p, IsScalarTower ℝ 𝕜 (G p)] [∀ p, CompleteSpace (G p)]

/-- **The form `∑ κ ∧ k`** on `N × M`, for `L²` forms `κ q p` on `N` with values in `G p` and linear
maps `k p` from `G p` to the `L²` forms on `M`. Its component of bidegree `(q, p)` is `k p ∘ κ q p`.
For a basis `g_i` of `G p` this is the sum of the products of the coefficients of `κ q p` with the
forms `k p g_i`. -/
noncomputable def prodForm (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) (k : ∀ p, G p →L[𝕜] LpForm I F p 2 μ)
    (κ : ∀ q p, LpForm J (G p) q 2 ν) (n : ℕ) : LpForm (J.prod I) F n 2 (ν.prod μ) :=
  (prodEquiv F n 𝕜 hg hν hμ).symm (WithLp.toLp 2 fun x => mapValues (k x.1.2) (κ x.1.1 x.1.2))

omit [∀ p, CompleteSpace (G p)] in
theorem component_prodForm (h : q + p = n) (k : ∀ p, G p →L[𝕜] LpForm I F p 2 μ)
    (κ : ∀ q p, LpForm J (G p) q 2 ν) :
    component 𝕜 hg hν hμ q p (prodForm hg hν hμ k κ n) = mapValues (k p) (κ q p) := by
  rw [component_apply h, prodForm, LinearIsometryEquiv.apply_symm_apply]

/-- **The rule of Leibniz** for `∑ κ ∧ k`, if the forms `k p g` on `M` are closed: then
`d (∑ κ ∧ k) = ∑ d κ ∧ k`. -/
theorem mhasWeakExtDeriv_prodForm {k : ∀ p, G p →L[𝕜] LpForm I F p 2 μ}
    (hk : ∀ p g, MHasWeakExtDeriv I B (k p g) fun _ => 0) {κ κ' : ∀ q p, LpForm J (G p) q 2 ν}
    (h0 : ∀ p, κ' 0 p = 0) (h : ∀ q p, MHasWeakExtDeriv J O (κ q p) (κ' (q + 1) p)) (n : ℕ) :
    MHasWeakExtDeriv (J.prod I) (O ×ˢ B) (prodForm hg hν hμ k κ n)
      (prodForm hg hν hμ k κ' (n + 1)) := by
  have h1 (p : ℕ) (w : LpForm I F (p + 1) 2 μ × LpForm I F p 2 μ)
      (hw : w ∈ (weakGraph I F p 2 μ B 𝕜).adjoint) : (k p).adjoint w.2 = 0 := by
    refine ext_inner_right 𝕜 fun g => ?_
    have h2 : (k p g, (0 : LpForm I F (p + 1) 2 μ)) ∈ weakGraph I F p 2 μ B 𝕜 :=
      Submodule.mem_relKer_iff.1 ((mem_relKer_weakGraph_iff (𝕜 := 𝕜) hμ).2 (hk p g))
    have h3 := (Submodule.mem_adjoint_iff _ _).1 hw _ _ h2
    rw [inner_zero_left, zero_sub, neg_eq_zero] at h3
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, ← inner_conj_symm, h3, map_zero]
  have h2 (q p : ℕ) (g : G p) : (slice 𝕜 (κ q p) g, slice 𝕜 (κ' (q + 1) p) g) ∈
      weakGraph J 𝕜 q 2 ν O 𝕜 :=
    (mem_weakGraph_iff hν).2 ((mhasWeakExtDeriv_iff_slice hν _ _).1 (h q p) g)
  rw [mhasWeakExtDeriv_prod_iff (𝕜 := 𝕜) hg hν hμ]
  refine ⟨?_, fun p w hw => ?_, fun q w => ?_, fun q p w hw => ?_⟩
  · rw [component_of_ne (by lia)]
    exact LinearMap.ext slice_zero
  · by_cases h' : 0 + p = n
    · rw [component_prodForm (by lia), component_prodForm h', h0, map_zero, slice_zero,
        slice_mapValues, h1 p w hw, map_zero]
    · rw [component_of_ne h', component_of_ne (by lia), slice_zero, slice_zero]
  · by_cases h' : q + 0 = n
    · rw [component_prodForm h', component_prodForm (by lia), slice_mapValues, slice_mapValues]
      exact h2 q 0 _
    · rw [component_of_ne h', component_of_ne (by lia), slice_zero, slice_zero]
      exact Submodule.zero_mem _
  · by_cases h' : q + (p + 1) = n
    · rw [component_prodForm h', component_prodForm (by lia), component_prodForm (by lia),
        slice_mapValues, slice_mapValues, slice_mapValues, h1 p w hw, map_zero, smul_zero, sub_zero]
      exact h2 q (p + 1) _
    · rw [component_of_ne h', component_of_ne (by lia), component_of_ne (by lia), slice_zero,
        slice_zero, slice_zero, smul_zero, sub_zero]
      exact Submodule.zero_mem _

theorem prodForm_mem_l2Closed {k : ∀ p, G p →L[𝕜] LpForm I F p 2 μ}
    (hk : ∀ p g, k p g ∈ l2Closed I F μ B 𝕜 p) {κ : ∀ q p, LpForm J (G p) q 2 ν}
    (h : ∀ q p, κ q p ∈ l2Closed J (G p) ν O 𝕜 q) (n : ℕ) :
    prodForm hg hν hμ k κ n ∈ l2Closed (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n := by
  have h1 : prodForm hg hν hμ k (fun q p => (0 : LpForm J (G p) q 2 ν)) (n + 1) = 0 :=
    ext_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ) fun q p hqp => by
      rw [component_prodForm hqp, map_zero, map_zero]
  have h2 := mhasWeakExtDeriv_prodForm (hg := hg) (hν := hν) (hμ := hμ)
    (fun p g => (mem_l2Closed_iff hμ).1 (hk p g)) (κ := κ)
    (κ' := fun q p => (0 : LpForm J (G p) q 2 ν)) (fun p => rfl)
    (fun q p => (mem_l2Closed_iff_zero hν).1 (h q p)) n
  rw [h1] at h2
  exact (mem_l2Closed_iff_zero (hν.prod hμ)).2 h2

theorem prodForm_mem_l2Exact {k : ∀ p, G p →L[𝕜] LpForm I F p 2 μ}
    (hk : ∀ p g, k p g ∈ l2Closed I F μ B 𝕜 p) {κ : ∀ q p, LpForm J (G p) q 2 ν}
    (h : ∀ q p, κ q p ∈ l2Exact J (G p) ν O 𝕜 q) :
    ∀ n : ℕ, prodForm hg hν hμ k κ n ∈ l2Exact (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n
  | 0 => mem_l2Exact_zero.2 <|
    ext_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ) fun q p hqp => by
      obtain ⟨rfl, rfl⟩ : q = 0 ∧ p = 0 := by lia
      rw [component_prodForm rfl, mem_l2Exact_zero.1 (h 0 0), map_zero, map_zero]
  | n + 1 => by
    choose l hl using fun q p => (mem_l2Exact_succ hν).1 (h (q + 1) p)
    exact (mem_l2Exact_succ (hν.prod hμ)).2 ⟨_, mhasWeakExtDeriv_prodForm
      (fun p g => (mem_l2Closed_iff hμ).1 (hk p g)) (fun p => mem_l2Exact_zero.1 (h 0 p)) hl n⟩

/-! ### Maps that vanish on the exact forms of `M` -/

variable {C : ∀ p, LpForm I F p 2 μ →L[𝕜] G p}

theorem mapValues_component_mem_l2Closed (hC : ∀ p, ∀ v ∈ l2Exact I F μ B 𝕜 p, C p v = 0)
    {u : LpForm (J.prod I) F n 2 (ν.prod μ)}
    (hu : u ∈ l2Closed (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n) (q p : ℕ) :
    mapValues (C p) (component 𝕜 hg hν hμ q p u) ∈ l2Closed J (G p) ν O 𝕜 q := by
  have h1 := mhasWeakExtDeriv_mapValues_component (hg := hg) (hν := hν) (hμ := hμ)
    (fun p u v huv => hC (p + 1) v ((mem_l2Exact_succ hμ).2 ⟨u, huv⟩))
    ((mem_l2Closed_iff_zero (hν.prod hμ)).1 hu) q p
  rw [map_zero, map_zero] at h1
  exact (mem_l2Closed_iff_zero hν).2 h1

theorem mapValues_component_mem_l2Exact (hC : ∀ p, ∀ v ∈ l2Exact I F μ B 𝕜 p, C p v = 0) :
    ∀ {n : ℕ} {v : LpForm (J.prod I) F n 2 (ν.prod μ)},
      v ∈ l2Exact (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n → ∀ q p,
        mapValues (C p) (component 𝕜 hg hν hμ q p v) ∈ l2Exact J (G p) ν O 𝕜 q
  | 0, v, hv, q, p => by
    rw [mem_l2Exact_zero.1 hv, map_zero, map_zero]
    exact Submodule.zero_mem _
  | n + 1, v, hv, q + 1, p => by
    obtain ⟨u, hu⟩ := (mem_l2Exact_succ (hν.prod hμ)).1 hv
    exact (mem_l2Exact_succ hν).2 ⟨_, mhasWeakExtDeriv_mapValues_component
      (fun p u v huv => hC (p + 1) v ((mem_l2Exact_succ hμ).2 ⟨u, huv⟩)) hu q p⟩
  | n + 1, v, hv, 0, 0 => by
    rw [component_of_ne (by lia), map_zero]
    exact Submodule.zero_mem _
  | n + 1, v, hv, 0, p + 1 => by
    obtain ⟨u, hu⟩ := (mem_l2Exact_succ (hν.prod hμ)).1 hv
    refine mem_l2Exact_zero.2 (slice_injective (𝕜 := 𝕜) hν (LinearMap.ext fun g => ?_))
    have h1 : ((C (p + 1)).adjoint g, (0 : LpForm I F p 2 μ)) ∈
        (weakGraph I F p 2 μ B 𝕜).adjoint := by
      refine (Submodule.mem_adjoint_iff _ _).2 fun a b hab => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hC (p + 1) b ⟨_, hab, rfl⟩, inner_zero_left,
        inner_zero_right, sub_zero]
    rw [slice_mapValues, slice_zero]
    exact (((mhasWeakExtDeriv_prod_iff (𝕜 := 𝕜) hg hν hμ u v).1 hu).bottom p _ h1).trans
      (map_zero _)

/-! ### Künneth's theorem with loss of domain -/

section loss

variable {hμ' : IsLocallyHaarOn I A μ'} {S : ∀ p, LpForm I F p 2 μ →L[𝕜] LpForm I F p 2 μ'}
  {k : ∀ p, G p →L[𝕜] LpForm I F p 2 μ'}
  {T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ'}

omit [∀ p, CompleteSpace (G p)] in
theorem prodMap_sub_comp (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    prodMap n hg hν hμ hμ' (fun p => S p - k p ∘L C p) u = prodMap n hg hν hμ hμ' S u -
      prodForm hg hν hμ' k (fun q p => mapValues (C p) (component 𝕜 hg hν hμ q p u)) n :=
  ext_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ') fun q p hqp => by
    rw [map_sub, component_prodMap, component_prodMap, component_prodForm hqp,
      mapValues_sub_apply, mapValues_comp]

variable (hg hν hμ hμ') in
omit [∀ p, CompleteSpace (G p)] in
/-- Let `S u - k (C u) = d (T u) + T (d u)` on `M`. Then `d (𝐓 u) = (1 ⊗ S) u - ∑ C u ∧ k` for a
closed form `u` on `O × B`. -/
theorem mhasWeakExtDeriv_prodHomotopy_of_closed
    (hT : IsHomotopy (fun p => weakGraph I F p 2 μ B 𝕜) (fun p => weakGraph I F p 2 μ' A 𝕜) T
      fun p => S p - k p ∘L C p) {u : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)}
    (hu : u ∈ l2Closed (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 (n + 1)) :
    MHasWeakExtDeriv (J.prod I) (O ×ˢ A) (prodHomotopy n hg hν hμ hμ' T u)
      (prodMap (n + 1) hg hν hμ hμ' S u - prodForm hg hν hμ' k
        (fun q p => mapValues (C p) (component 𝕜 hg hν hμ q p u)) (n + 1) :
          LpForm (J.prod I) F (n + 1) 2 (ν.prod μ')) := by
  have h1 := mhasWeakExtDeriv_prodHomotopy hg hν hμ hμ' hT
    ((mem_l2Closed_iff_zero (hν.prod hμ)).1 hu)
  rwa [map_zero, sub_zero, prodMap_sub_comp] at h1

variable (hg hν hμ hμ') in
omit [∀ p, CompleteSpace (G p)] in
/-- **Künneth's theorem, from a homotopy on `M`.** Let `S u - k (C u) = d (T u) + T (d u)` on `M`
with bounded maps. If `u` is closed on `O × B`, then on `O × A` the form `(1 ⊗ S) u` is the sum of
`∑ κ ∧ k` with `κ q p = C u ^ (q, p)` and of an exact form. In degree 0 the exact form is 0. -/
theorem prodMap_sub_prodForm_mem_l2Exact
    (hT : IsHomotopy (fun p => weakGraph I F p 2 μ B 𝕜) (fun p => weakGraph I F p 2 μ' A 𝕜) T
      fun p => S p - k p ∘L C p) :
    ∀ {n : ℕ} {u : LpForm (J.prod I) F n 2 (ν.prod μ)},
      u ∈ l2Closed (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n → prodMap n hg hν hμ hμ' S u -
        prodForm hg hν hμ' k (fun q p => mapValues (C p) (component 𝕜 hg hν hμ q p u)) n ∈
          l2Exact (J.prod I) F (ν.prod μ') (O ×ˢ A) 𝕜 n
  | 0, u, hu => by
    rw [← prodMap_sub_comp, mem_l2Exact_zero, ← prodHomotopy_zero hg hν hμ hμ' hT
      ((mem_l2Closed_iff_zero (hν.prod hμ)).1 hu), map_zero]
  | n + 1, u, hu => (mem_l2Exact_succ (hν.prod hμ')).2
      ⟨_, mhasWeakExtDeriv_prodHomotopy_of_closed hg hν hμ hμ' hT hu⟩

/-- **Künneth's theorem with loss of domain.** Let `A ⊆ B` be open in `M`, and let
`u - k (C u) = d (T u) + T (d u)` on `A` for the forms `u` in `L²` on `B`, with bounded maps in `L²`
and `C (d u) = 0`. Then for every manifold `N` a closed form `u` on `O × B` is, on `O × A`, the sum
of `∑ κ ∧ k` and of `d e`, where the forms `κ` on `O` are closed and `‖e‖ ≤ a ‖u‖`. Nothing is lost
in `N`. For a relatively compact set `A` such maps exist, see
`LpForm.exists_isHomotopy_of_isCompact_closure`. -/
theorem exists_primitive_prod (hle : μ' ≤ μ) (hle' : ν.prod μ' ≤ ν.prod μ)
    (hC : ∀ p, ∀ v ∈ l2Exact I F μ B 𝕜 p, C p v = 0)
    (hT : IsHomotopy (fun p => weakGraph I F p 2 μ B 𝕜) (fun p => weakGraph I F p 2 μ' A 𝕜) T
      fun p => ofMeasureLE 𝕜 hle - k p ∘L C p) {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ p ≤ n, ‖T p‖ ≤ a)
    {u : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)}
    (hu : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u fun _ => 0) :
    ∃ e : LpForm (J.prod I) F n 2 (ν.prod μ'), ‖e‖ ≤ a * ‖u‖ ∧
      (∀ q p, MHasWeakExtDeriv J O (mapValues (C p) (component 𝕜 hg hν hμ q p u)) fun _ => 0) ∧
      MHasWeakExtDeriv (J.prod I) (O ×ˢ A) e (ofMeasureLE 𝕜 hle' u - prodForm hg hν hμ' k
        (fun q p => mapValues (C p) (component 𝕜 hg hν hμ q p u)) (n + 1) :
          LpForm (J.prod I) F (n + 1) 2 (ν.prod μ')) := by
  have hu' := (mem_l2Closed_iff (𝕜 := 𝕜) (hν.prod hμ)).2 hu
  refine ⟨prodHomotopy n hg hν hμ hμ' T u,
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_prodHomotopy_le T ha0 ha) (norm_nonneg _)),
    fun q p => (mem_l2Closed_iff hν).1 (mapValues_component_mem_l2Closed hC hu' q p), ?_⟩
  have h1 := mhasWeakExtDeriv_prodHomotopy_of_closed hg hν hμ hμ' hT hu'
  rwa [prodMap_ofMeasureLE hle hle'] at h1

omit [∀ p, CompleteSpace (G p)] in
/-- The same in degree 0: a closed function on `O × B` is `∑ κ ∧ k` on `O × A`. -/
theorem eq_prodForm_of_closed (hle : μ' ≤ μ) (hle' : ν.prod μ' ≤ ν.prod μ)
    (hT : IsHomotopy (fun p => weakGraph I F p 2 μ B 𝕜) (fun p => weakGraph I F p 2 μ' A 𝕜) T
      fun p => ofMeasureLE 𝕜 hle - k p ∘L C p) {u : LpForm (J.prod I) F 0 2 (ν.prod μ)}
    (hu : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u fun _ => 0) :
    ofMeasureLE 𝕜 hle' u =
      prodForm hg hν hμ' k (fun q p => mapValues (C p) (component 𝕜 hg hν hμ q p u)) 0 := by
  have h1 := prodMap_sub_prodForm_mem_l2Exact hg hν hμ hμ' hT
    ((mem_l2Closed_iff (𝕜 := 𝕜) (hν.prod hμ)).2 hu)
  rw [prodMap_ofMeasureLE hle hle', mem_l2Exact_zero, sub_eq_zero] at h1
  exact h1

end loss

/-! ### Künneth's theorem without loss of domain -/

variable {k : ∀ p, G p →L[𝕜] LpForm I F p 2 μ}
  {T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ}

theorem prodMap_id (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    prodMap n hg hν hμ hμ (fun p => ContinuousLinearMap.id 𝕜 (LpForm I F p 2 μ)) u = u :=
  ext_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ) fun q p _ => by
    rw [component_prodMap, mapValues_id]

variable (hg hν hμ) in
/-- The map `[u] ↦ [C u ^ (q, p)]` from the `L²` cohomology of `O × B` to the `L²` cohomology of `O`
with values in `G p`, for bounded maps `C p` on the forms on `B` that vanish on the exact forms. -/
noncomputable def kunnethMap (hC : ∀ p, ∀ v ∈ l2Exact I F μ B 𝕜 p, C p v = 0) (n q p : ℕ) :
    L2Cohomology (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n →ₗ[𝕜] L2Cohomology J (G p) ν O 𝕜 q :=
  Submodule.mapQ _ _ ((mapValues (C p) ∘L component 𝕜 hg hν hμ q p).toLinearMap.restrict
    fun _ hu => mapValues_component_mem_l2Closed hC hu q p)
      fun _ hu => mapValues_component_mem_l2Exact hC hu q p

theorem kunnethMap_mk (hC : ∀ p, ∀ v ∈ l2Exact I F μ B 𝕜 p, C p v = 0)
    {u : LpForm (J.prod I) F n 2 (ν.prod μ)}
    (hu : u ∈ l2Closed (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n) (q p : ℕ) :
    kunnethMap hg hν hμ hC n q p (L2Cohomology.mk u hu) =
      L2Cohomology.mk (mapValues (C p) (component 𝕜 hg hν hμ q p u))
        (mapValues_component_mem_l2Closed hC hu q p) := rfl

variable (hg hν hμ) in
/-- **Künneth's theorem for `L²` cohomology.** Let `u - k (C u) = d (T u) + T (d u)` on `B` in `M`,
with bounded maps in `L²`, where the forms `k g` are closed, `C (d u) = 0` and `C (k g) = g`. Then
for every manifold `N` the `L²` cohomology of `O × B` in degree `n` is the sum over `q + p = n` of
the `L²` cohomology of `O` in degree `q` with values in `G p`. The class of `u` is mapped to the
classes of the forms `C u ^ (q, p)`. If `d` has closed range on `B`, one can take the harmonic forms
for `G p`. Nothing is assumed about the range of `d` on `N`. -/
noncomputable def kunnethEquiv (hk : ∀ p g, k p g ∈ l2Closed I F μ B 𝕜 p)
    (hC : ∀ p, ∀ v ∈ l2Exact I F μ B 𝕜 p, C p v = 0) (hCk : ∀ p g, C p (k p g) = g)
    (hT : IsHomotopy (fun p => weakGraph I F p 2 μ B 𝕜) (fun p => weakGraph I F p 2 μ B 𝕜) T
      fun p => ContinuousLinearMap.id 𝕜 _ - k p ∘L C p) (n : ℕ) :
    L2Cohomology (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n ≃ₗ[𝕜]
      ∀ x : Finset.antidiagonal n, L2Cohomology J (G x.1.2) ν O 𝕜 x.1.1 :=
  .ofBijective (LinearMap.pi fun x : Finset.antidiagonal n =>
    kunnethMap hg hν hμ hC n x.1.1 x.1.2) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := L2Cohomology.exists_mk c
      rw [L2Cohomology.mk_eq_zero]
      have h1 : prodForm hg hν hμ k
          (fun q p => mapValues (C p) (component 𝕜 hg hν hμ q p u)) n ∈
            l2Exact (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n := by
        refine prodForm_mem_l2Exact hk (fun q p => ?_) n
        by_cases hqp : q + p = n
        · have h0 : kunnethMap hg hν hμ hC n q p (L2Cohomology.mk u hu) = 0 :=
            congrFun hc ⟨(q, p), Finset.mem_antidiagonal.2 hqp⟩
          rwa [kunnethMap_mk, L2Cohomology.mk_eq_zero] at h0
        · rw [component_of_ne hqp, map_zero]
          exact Submodule.zero_mem _
      have h2 := prodMap_sub_prodForm_mem_l2Exact hg hν hμ hμ hT hu
      rw [prodMap_id] at h2
      simpa using add_mem h2 h1
    · choose κ hκ hκc using fun x => L2Cohomology.exists_mk (c x)
      let κ' (q p : ℕ) : LpForm J (G p) q 2 ν :=
        if h : q + p = n then κ ⟨(q, p), Finset.mem_antidiagonal.2 h⟩ else 0
      have h1 (q p : ℕ) : κ' q p ∈ l2Closed J (G p) ν O 𝕜 q := by
        by_cases h : q + p = n
        · simpa only [κ', dite_eq_left h] using hκ ⟨(q, p), Finset.mem_antidiagonal.2 h⟩
        · simpa only [κ', dite_eq_right h] using Submodule.zero_mem _
      refine ⟨L2Cohomology.mk (prodForm hg hν hμ k κ' n) (prodForm_mem_l2Closed hk h1 n),
        funext fun x => ?_⟩
      obtain ⟨⟨q, p⟩, hx⟩ := x
      have h2 := Finset.mem_antidiagonal.1 hx
      refine Eq.trans ?_ (hκc ⟨(q, p), hx⟩)
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change mapValues (C p) (component 𝕜 hg hν hμ q p (prodForm hg hν hμ k κ' n)) = _
      rw [component_prodForm h2, ← mapValues_comp,
        show C p ∘L k p = .id 𝕜 (G p) from ContinuousLinearMap.ext (hCk p), mapValues_id]
      exact dite_eq_left h2

/-- The components of `kunnethEquiv` are the maps `[u] ↦ [C u^{q,p}]`. -/
theorem kunnethEquiv_apply (hk : ∀ p g, k p g ∈ l2Closed I F μ B 𝕜 p)
    (hC : ∀ p, ∀ v ∈ l2Exact I F μ B 𝕜 p, C p v = 0) (hCk : ∀ p g, C p (k p g) = g)
    (hT : IsHomotopy (fun p => weakGraph I F p 2 μ B 𝕜) (fun p => weakGraph I F p 2 μ B 𝕜) T
      fun p => ContinuousLinearMap.id 𝕜 _ - k p ∘L C p)
    (c : L2Cohomology (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n) (x : Finset.antidiagonal n) :
    kunnethEquiv hg hν hμ hk hC hCk hT n c x = kunnethMap hg hν hμ hC n x.1.1 x.1.2 c := rfl

end prodForm

/-! ### Harmonic forms on the second factor -/

section harmonic

variable [∀ p, FiniteDimensional 𝕜 (harmonic I F μ B 𝕜 p)] [T2Space M]

/-- **Künneth's theorem for `L²` cohomology, with harmonic forms.** If on `B` the exact forms are
closed in `L²`, and the spaces of harmonic forms have finite dimension `b p`, then for every
manifold `N` the `L²` cohomology of `O × B` in degree `n` is the sum over `q + p = n` of `b p`
copies of the scalar `L²` cohomology of `O` in degree `q`. -/
theorem nonempty_kunnethEquiv (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ)
    (h : ∀ p, IsClosed (l2Exact I F μ B 𝕜 p : Set (LpForm I F p 2 μ)))
    (n : ℕ) : Nonempty (L2Cohomology (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n ≃ₗ[𝕜]
      ∀ x : Finset.antidiagonal n, Fin (finrank 𝕜 (harmonic I F μ B 𝕜 x.1.2)) →
        L2Cohomology J 𝕜 ν O 𝕜 x.1.1) := by
  choose a ha h1 using fun p => exists_primitive_of_isClosed_l2Exact hμ (h (p + 1))
  obtain ⟨T, -, -, -, hT⟩ := exists_isHomotopy_harmonicFrame (𝕜 := 𝕜) hμ ha h1
  have hk (p : ℕ) (g : EuclideanSpace 𝕜 (Fin (finrank 𝕜 (harmonic I F μ B 𝕜 p)))) :
      (harmonicFrame I F μ B 𝕜 p).toContinuousLinearMap g ∈ l2Closed I F μ B 𝕜 p :=
    ((harmonic_eq_l2Closed_inf hμ p).le (harmonicFrame_mem p g)).1
  have hC (p : ℕ) (v : LpForm I F p 2 μ) (hv : v ∈ l2Exact I F μ B 𝕜 p) :
      harmonicCoeff I F μ B 𝕜 p v = 0 :=
    harmonicCoeff_eq_zero p (Submodule.isOrtho_iff_le.1 (isOrtho_harmonic_l2Exact hμ p).symm hv)
  have e := kunnethEquiv hg hν hμ hk hC harmonicCoeff_harmonicFrame hT n
  have e' (x : Finset.antidiagonal n) := L2Cohomology.piEquiv (𝕜 := 𝕜) (n := x.1.1) hν
    (Fin (finrank 𝕜 (harmonic I F μ B 𝕜 x.1.2)))
  exact ⟨e.trans (LinearEquiv.piCongrRight e')⟩

/-- **The dimension of the `L²` cohomology of a product.** On `B` the exact forms are closed in
`L²`; the dimensions are finite. -/
theorem finrank_l2Cohomology_prod (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ)
    (h : ∀ p, IsClosed (l2Exact I F μ B 𝕜 p : Set (LpForm I F p 2 μ)))
    [∀ q, FiniteDimensional 𝕜 (L2Cohomology J 𝕜 ν O 𝕜 q)] (n : ℕ) :
    finrank 𝕜 (L2Cohomology (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 n) =
      ∑ x ∈ Finset.antidiagonal n, finrank 𝕜 (L2Cohomology J 𝕜 ν O 𝕜 x.1) *
        finrank 𝕜 (L2Cohomology I F μ B 𝕜 x.2) := by
  obtain ⟨e⟩ := nonempty_kunnethEquiv (𝕜 := 𝕜) (F := F) hg hν hμ h n
  rw [e.finrank_eq, finrank_pi_fintype 𝕜, ← Finset.sum_coe_sort (Finset.antidiagonal n)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [finrank_pi_fintype 𝕜, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm, (harmonicEquivL2 F x.1.2 𝕜 hμ (h x.1.2)).finrank_eq]

end harmonic

/-! ### The constant for primitives on a product -/

section constant

private theorem sum_antidiagonal_succ_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {f g : ℕ → ℕ → ℝ}
    (hf : ∀ q p, 0 ≤ f q p) (hg : ∀ q p, 0 ≤ g q p) :
    ∑ x ∈ Finset.antidiagonal n, (a ^ 2 * f x.1 (x.2 + 1) + b ^ 2 * g (x.1 + 1) x.2) ≤
      max a b ^ 2 * ∑ x ∈ Finset.antidiagonal (n + 1), (f x.1 x.2 + g x.1 x.2) := by
  have h1 : ∑ x ∈ Finset.antidiagonal n, f x.1 (x.2 + 1) ≤
      ∑ x ∈ Finset.antidiagonal (n + 1), f x.1 x.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ' (f := fun x => f x.1 x.2)]
    exact le_add_of_nonneg_left (hf _ _)
  have h2 : ∑ x ∈ Finset.antidiagonal n, g (x.1 + 1) x.2 ≤
      ∑ x ∈ Finset.antidiagonal (n + 1), g x.1 x.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun x => g x.1 x.2)]
    exact le_add_of_nonneg_left (hg _ _)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
  refine add_le_add (mul_le_mul (pow_le_pow_left₀ ha (le_max_left a b) 2) h1
    (Finset.sum_nonneg fun x _ => hf _ _) (sq_nonneg _)) (mul_le_mul
      (pow_le_pow_left₀ hb (le_max_right a b) 2) h2 (Finset.sum_nonneg fun x _ => hg _ _)
        (sq_nonneg _))

variable [T2Space M] [∀ p, (harmonic I F μ B 𝕜 p).HasOrthogonalProjection]

omit [RiemannianBundle fun z : N × M => TangentSpace (J.prod I) z]
  [IsContinuousRiemannianBundle (E' × E) fun z : N × M => TangentSpace (J.prod I) z]
  [MeasurableSpace E'] [BorelSpace E'] [T2Space M] in
/-- The theorem of Pythagoras for the values of a form, with the harmonic forms on `M`. -/
private theorem norm_sq_harmonic_add {p q : ℕ} (S : LpForm I F n 2 μ →L[𝕜] LpForm I F p 2 μ)
    (hS : ∀ u, S u ∈ (harmonic I F μ B 𝕜 p)ᗮ) (θ : LpForm J (LpForm I F n 2 μ) q 2 ν)
    (l : LpForm J (LpForm I F p 2 μ) q 2 ν) :
    ‖mapValues S θ + mapValues (harmonic I F μ B 𝕜 p).starProjection l‖ ^ 2 =
      ‖mapValues S θ‖ ^ 2 + ‖mapValues (harmonic I F μ B 𝕜 p).starProjection l‖ ^ 2 :=
  norm_sq_mapValues_add (fun x y => (Submodule.mem_orthogonal' _ _).1 (hS x) _
    (Submodule.starProjection_apply_mem _ y)) θ l

omit [RiemannianBundle fun z : N × M => TangentSpace (J.prod I) z]
  [IsContinuousRiemannianBundle (E' × E) fun z : N × M => TangentSpace (J.prod I) z]
  [MeasurableSpace E'] [BorelSpace E'] [T2Space M] in
/-- One component of the primitive in `exists_primitive_prod_le_max`. -/
private theorem norm_sq_component_le {p q : ℕ} {a b : ℝ}
    {T : LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ} (hT : ‖T‖ ≤ a)
    (hT' : ∀ u, T u ∈ (harmonic I F μ B 𝕜 p)ᗮ) (hT0 : ∀ u ∈ harmonic I F μ B 𝕜 (p + 1), T u = 0)
    (θ : LpForm J (LpForm I F (p + 1) 2 μ) q 2 ν) {l : LpForm J (LpForm I F p 2 μ) q 2 ν} {c : ℝ}
    (hl : ‖l‖ ≤ b * c) :
    ‖(-1 : 𝕜) ^ q • mapValues T θ + mapValues (harmonic I F μ B 𝕜 p).starProjection l‖ ^ 2 ≤
      a ^ 2 * ‖mapValues (.id 𝕜 _ - (harmonic I F μ B 𝕜 (p + 1)).starProjection) θ‖ ^ 2 +
        b ^ 2 * c ^ 2 := by
  have h1 : T ∘L (.id 𝕜 _ - (harmonic I F μ B 𝕜 (p + 1)).starProjection) = T := by
    refine ContinuousLinearMap.ext fun u => (map_sub T _ _).trans ?_
    exact (congrArg _ (hT0 _ (Submodule.starProjection_apply_mem _ u))).trans (sub_zero _)
  rw [← mapValues_smul_apply, norm_sq_harmonic_add _ fun u => Submodule.smul_mem _ _ (hT' u),
    ← mul_pow, ← mul_pow]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  · rw [mapValues_smul_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    conv_lhs => rw [← h1, mapValues_comp]
    exact (norm_mapValues_le _ _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  · exact (norm_mapValues_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (Submodule.starProjection_norm_le _)).trans hl)

omit [∀ p, (harmonic I F μ B 𝕜 p).HasOrthogonalProjection] in
/-- **The constant for primitives on a product.** If the exact forms on `B` have primitives with
`‖w‖ ≤ a ‖v‖` and the exact scalar forms on `O` have primitives with `‖w‖ ≤ b ‖v‖`, in all degrees,
then the exact forms on `O × B` have primitives with `‖w‖ ≤ max a b ‖v‖`. The spaces of harmonic
forms may have infinite dimension. -/
theorem exists_primitive_prod_le_max (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : ∀ p (u : LpForm I F p 2 μ) (v : LpForm I F (p + 1) 2 μ), MHasWeakExtDeriv I B u v →
      ∃ w : LpForm I F p 2 μ, MHasWeakExtDeriv I B w v ∧ ‖w‖ ≤ a * ‖v‖)
    (hN : ∀ q (u : LpForm J 𝕜 q 2 ν) (v : LpForm J 𝕜 (q + 1) 2 ν), MHasWeakExtDeriv J O u v →
      ∃ w : LpForm J 𝕜 q 2 ν, MHasWeakExtDeriv J O w v ∧ ‖w‖ ≤ b * ‖v‖)
    {u : LpForm (J.prod I) F n 2 (ν.prod μ)} {v : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)}
    (huv : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) u v) :
    ∃ w : LpForm (J.prod I) F n 2 (ν.prod μ), MHasWeakExtDeriv (J.prod I) (O ×ˢ B) w v ∧
      ‖w‖ ≤ max a b * ‖v‖ := by
  have (p : ℕ) : CompleteSpace (harmonic I F μ B 𝕜 p) := (isClosed_harmonic hμ p).completeSpace_coe
  obtain ⟨T, hT, hT', hT0, hTh⟩ := exists_isHomotopy_harmonic (𝕜 := 𝕜) hμ (a := fun _ => a)
    (fun _ => ha) hM
  -- the projection to the harmonic forms on `M`
  let P (p : ℕ) := (harmonic I F μ B 𝕜 p).starProjection
  have hP (p : ℕ) : P p ∘L P p = P p := (harmonic I F μ B 𝕜 p).isIdempotentElem_starProjection
  have hk (p : ℕ) (g) : MHasWeakExtDeriv I B (P p g) fun _ => 0 :=
    (mem_l2Closed_iff (𝕜 := 𝕜) hμ).1 ((harmonic_eq_l2Closed_inf hμ p).le
      ((harmonic I F μ B 𝕜 p).starProjection_apply_mem g)).1
  have hC (p : ℕ) (v : LpForm I F p 2 μ) (hv : v ∈ l2Exact I F μ B 𝕜 p) : P p v = 0 :=
    (harmonic I F μ B 𝕜 p).starProjection_apply_eq_zero_iff.2
      (Submodule.isOrtho_iff_le.1 (isOrtho_harmonic_l2Exact hμ p).symm hv)
  have hv : v ∈ l2Exact (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 (n + 1) :=
    (mem_l2Exact_succ (hν.prod hμ)).2 ⟨u, huv⟩
  let κ (q p : ℕ) := mapValues (P p) (component 𝕜 hg hν hμ q p v)
  have h1 (q p : ℕ) : κ q p ∈ l2Exact J _ ν O 𝕜 q :=
    mapValues_component_mem_l2Exact (hg := hg) (hν := hν) hC hv q p
  choose l0 hl0 using fun q p => (mem_l2Exact_succ hν).1 (h1 (q + 1) p)
  choose l hl hl' using fun q p => exists_primitive_hilbert hν hb (hN q) (hl0 q p)
  have h2 : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) (prodHomotopy n hg hν hμ hμ T v)
      (v - prodForm hg hν hμ P κ (n + 1) : LpForm (J.prod I) F (n + 1) 2 (ν.prod μ)) := by
    have h3 := mhasWeakExtDeriv_prodHomotopy_of_closed hg hν hμ hμ (S := fun p => .id 𝕜 _)
      (k := P) (C := P) (T := T) (by simpa only [hP] using hTh)
      (l2Exact_le_l2Closed (hν.prod hμ) _ hv)
    rwa [prodMap_id] at h3
  have h3 : MHasWeakExtDeriv (J.prod I) (O ×ˢ B) (prodForm hg hν hμ P l n)
      (prodForm hg hν hμ P κ (n + 1)) :=
    mhasWeakExtDeriv_prodForm hk (fun p => mem_l2Exact_zero.1 (h1 0 p)) hl n
  refine ⟨prodHomotopy n hg hν hμ hμ T v + prodForm hg hν hμ P l n, ?_, ?_⟩
  · have h4 := add_mem ((mem_weakGraph_iff (𝕜 := 𝕜) (hν.prod hμ)).2 h2)
      ((mem_weakGraph_iff (𝕜 := 𝕜) (hν.prod hμ)).2 h3)
    rw [Prod.mk_add_mk, sub_add_cancel] at h4
    exact (mem_weakGraph_iff (𝕜 := 𝕜) (hν.prod hμ)).1 h4
  · refine le_of_sq_le_sq ?_ (mul_nonneg (ha.trans (le_max_left a b)) (norm_nonneg v))
    rw [mul_pow, norm_sq_eq_sum_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ),
      norm_sq_eq_sum_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ) v]
    refine (Finset.sum_le_sum fun x hx => ?_).trans ((sum_antidiagonal_succ_le ha hb
      (f := fun q p => ‖mapValues (.id 𝕜 _ - P p) (component 𝕜 hg hν hμ q p v)‖ ^ 2)
      (g := fun q p => ‖κ q p‖ ^ 2) (fun q p => sq_nonneg _) fun q p => sq_nonneg _).trans_eq
        (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)))
    · rw [map_add, component_prodHomotopy, component_prodForm (Finset.mem_antidiagonal.1 hx)]
      exact norm_sq_component_le (hT _)
        (fun u => Submodule.orthogonal_le (harmonic_le_ker _) (hT' _ u)) (hT0 _) _ (hl' _ _)
    · rw [← norm_sq_harmonic_add _ fun y => Submodule.sub_starProjection_mem_orthogonal y,
        mapValues_sub_apply, mapValues_id, sub_add_cancel]

end constant

end LpForm
