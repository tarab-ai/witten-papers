/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Kunneth
import Geomlib.Manifold.L2.ProductWedge

/-!
# The product of an `L²` form on `N` and an `L²` form on `M`

For a scalar form `η` in `L²` on `N` and a form `u` in `L²` on `M`, the wedge product
`pr₁^* η ∧ pr₂^* u` is in `L²` on `N × M`, and its norm is `‖η‖ ‖u‖`.

## Main definition

* `LpForm.wedgeProd hg hν hμ η u`: this form.

## Main results

* `LpForm.coeFn_wedgeProd`: it is the wedge product of the pullbacks, almost everywhere.
* `LpForm.component_wedgeProd`: its component of bidegree `(q, p)` is `u` times `η`, and
  `LpForm.component_wedgeProd_of_ne`: the other components are zero.
* `LpForm.norm_wedgeProd`: `‖pr₁^* η ∧ pr₂^* u‖ = ‖η‖ ‖u‖`.
* `LpForm.mhasWeakExtDeriv_wedgeProd`: if `u` is closed, then `d (η ∧ u) = d η ∧ u`.
* `LpForm.wedgeProd_mem_l2Exact_iff`: **if `u` is closed and not a limit of exact forms, then
  `η ∧ u` is exact on `O × B` if and only if `η` is exact on `O`.**
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] {n p q p' q' : ℕ} {O : Set N} {B : Set M}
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
  {ν : Measure N} {μ : Measure M}
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace E] [BorelSpace E]

namespace LpForm

/-- **The form `pr₁^* η ∧ pr₂^* u`** in `L²` on `N × M`, see `coeFn_wedgeProd`. -/
noncomputable def wedgeProd (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hμ : IsLocallyHaarOn I B μ) (η : LpForm J 𝕜 q 2 ν) (u : LpForm I F p 2 μ) :
    LpForm (J.prod I) F (p + q) 2 (ν.prod μ) :=
  prodForm hg hν hμ (G := fun _ => 𝕜) (fun p' => ContinuousLinearMap.toSpanSingleton 𝕜
    (Function.update (fun p => (0 : LpForm I F p 2 μ)) p u p'))
    (fun q' _ => Function.update (fun q => (0 : LpForm J 𝕜 q 2 ν)) q η q') (p + q)

variable {hg : IsProdMetric J N I M} {hν : IsLocallyHaarOn J O ν} {hμ : IsLocallyHaarOn I B μ}

theorem component_wedgeProd (η : LpForm J 𝕜 q 2 ν) (u : LpForm I F p 2 μ) :
    component 𝕜 hg hν hμ q p (wedgeProd hg hν hμ η u) =
      mapValues (ContinuousLinearMap.toSpanSingleton 𝕜 u) η := by
  rw [wedgeProd, component_prodForm (add_comm q p), Function.update_self, Function.update_self]

theorem component_wedgeProd_of_ne (η : LpForm J 𝕜 q 2 ν) (u : LpForm I F p 2 μ) (hq : q' ≠ q) :
    component 𝕜 hg hν hμ q' p' (wedgeProd hg hν hμ η u) = 0 := by
  by_cases h : q' + p' = p + q
  · rw [wedgeProd, component_prodForm h, Function.update_of_ne hq, map_zero]
  · exact component_of_ne h _

/-- **The form `wedgeProd η u` is the wedge product of the pullbacks of `η` and `u`.** -/
theorem coeFn_wedgeProd (η : LpForm J 𝕜 q 2 ν) (u : LpForm I F p 2 μ) :
    ∀ᵐ z ∂ν.prod μ, wedgeProd hg hν hμ η u z =
      mwedge (mpullbackForm (J.prod I) J Prod.fst η) (mpullbackForm (J.prod I) I Prod.snd u) z := by
  have := hν.sigmaFinite
  have := hμ.sigmaFinite
  refine ae_eq_of_formBidegree (LpForm.aestronglyMeasurable _)
    ((AEStronglyMeasurableForm.mpullbackForm_fst (LpForm.aestronglyMeasurable η)).mwedge
      (AEStronglyMeasurableForm.mpullbackForm_snd (LpForm.aestronglyMeasurable u)))
    fun q' p' h => ?_
  have h1 := coeFn_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ) h
    (wedgeProd hg hν hμ η u)
  by_cases hq : q' = q
  · subst hq
    obtain rfl : p' = p := by lia
    rw [component_wedgeProd] at h1
    filter_upwards [h1, coeFn_mapValues (ContinuousLinearMap.toSpanSingleton 𝕜 u) η]
      with y h2 h3 b
    filter_upwards [h2 b, coeFn_smul (η y b) u] with m h4 h5
    refine h4.symm.trans (Eq.trans ?_ (h5.trans (formBidegree_mwedge _ _ y m b).symm))
    exact congrArg (fun T : TangentSpace J y [⋀^Fin q']→L[ℝ] LpForm I F p' 2 μ => T b m) h3
  · rw [component_wedgeProd_of_ne η u hq] at h1
    filter_upwards [h1, LpForm.coeFn_zero (I := J) (n := q') (p := 2) (μ := ν)
      (F := LpForm I F p' 2 μ)] with y h2 h3 b
    filter_upwards [h2 b, LpForm.coeFn_zero (I := I) (F := F) (n := p') (p := 2) (μ := μ)]
      with m h4 h5
    have h6 := congrArg (fun T : TangentSpace J y [⋀^Fin q']→L[ℝ]
      TangentSpace I m [⋀^Fin p']→L[ℝ] F => T b) (formBidegree_mwedge_of_ne η u h hq y m)
    refine h4.symm.trans (Eq.trans ?_ (h5.trans h6.symm))
    exact congrArg (fun T : TangentSpace J y [⋀^Fin q']→L[ℝ] LpForm I F p' 2 μ => T b m) h3

omit [MeasurableSpace E'] [BorelSpace E'] in
/-- The norm of the constant multiples of a vector `y`, with coefficients in a scalar form. -/
theorem norm_mapValues_toSpanSingleton {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [InnerProductSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y] (y : Y) (η : LpForm J 𝕜 q 2 ν) :
    ‖mapValues (ContinuousLinearMap.toSpanSingleton 𝕜 y) η‖ = ‖η‖ * ‖y‖ := by
  by_cases hy : y = 0
  · subst hy
    rw [ContinuousLinearMap.toSpanSingleton_zero, norm_zero, mul_zero]
    exact ((norm_mapValues_le _ _).trans_eq (by rw [norm_zero, zero_mul])).antisymm (norm_nonneg _)
  · have h1 : ‖((‖y‖ : 𝕜)⁻¹ • y)‖ = 1 := norm_smul_inv_norm hy
    have h2 : ContinuousLinearMap.toSpanSingleton 𝕜 y = (‖y‖ : 𝕜) •
        (LinearIsometry.toSpanSingleton 𝕜 Y h1).toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun c => ?_
      change c • y = (‖y‖ : 𝕜) • c • (‖y‖ : 𝕜)⁻¹ • y
      rw [smul_comm, smul_inv_smul₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy))]
    rw [h2, mapValues_smul_apply, norm_smul, norm_mapValues_linearIsometry, mul_comm]
    simp

theorem norm_wedgeProd (η : LpForm J 𝕜 q 2 ν) (u : LpForm I F p 2 μ) :
    ‖wedgeProd hg hν hμ η u‖ = ‖η‖ * ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq_sum_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ),
    Finset.sum_eq_single_of_mem (q, p) (Finset.mem_antidiagonal.2 (add_comm q p)),
    component_wedgeProd,
    norm_mapValues_toSpanSingleton]
  rintro ⟨q', p'⟩ h1 h2
  have h3 : q' ≠ q := by
    rintro rfl
    have h4 : q' + p' = p + q' := Finset.mem_antidiagonal.1 h1
    exact h2 (Prod.ext rfl (by simpa using (by lia : p' = p)))
  rw [component_wedgeProd_of_ne η u h3, norm_zero, zero_pow two_ne_zero]

omit [CompleteSpace F] in
private theorem closed_family {u : LpForm I F p 2 μ} (hu : u ∈ l2Closed I F μ B 𝕜 p) (p' : ℕ)
    (c : 𝕜) : ContinuousLinearMap.toSpanSingleton 𝕜
      (Function.update (fun p => (0 : LpForm I F p 2 μ)) p u p') c ∈ l2Closed I F μ B 𝕜 p' := by
  refine Submodule.smul_mem _ c ?_
  by_cases h : p' = p
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact Submodule.zero_mem _

/-- The product and the restriction to a smaller set of the second factor. -/
theorem ofMeasureLE_wedgeProd {A : Set M} {μ' : Measure M} (hμ' : IsLocallyHaarOn I A μ')
    (hle : μ' ≤ μ) (hle' : ν.prod μ' ≤ ν.prod μ) (η : LpForm J 𝕜 q 2 ν) (u : LpForm I F p 2 μ) :
    ofMeasureLE 𝕜 hle' (wedgeProd hg hν hμ η u) =
      wedgeProd hg hν hμ' η (ofMeasureLE 𝕜 hle u) := by
  refine ext_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := hμ') fun q' p' h => ?_
  rw [component_ofMeasureLE (hμ := hμ) hμ' hle hle']
  by_cases hq : q' = q
  · subst hq
    obtain rfl : p' = p := by lia
    rw [component_wedgeProd, component_wedgeProd, ← mapValues_comp]
    exact congrArg (mapValues · η) (ContinuousLinearMap.ext fun c =>
      (ofMeasureLE 𝕜 hle).map_smul c u)
  · rw [component_wedgeProd_of_ne η u hq, component_wedgeProd_of_ne η _ hq, map_zero]

variable (hg hν hμ) in
/-- **The derivative of the product with a closed form**: `d (η ∧ u) = d η ∧ u`. -/
theorem mhasWeakExtDeriv_wedgeProd {η : LpForm J 𝕜 q 2 ν} {η' : LpForm J 𝕜 (q + 1) 2 ν}
    (hη : MHasWeakExtDeriv J O η η') {u : LpForm I F p 2 μ} (hu : u ∈ l2Closed I F μ B 𝕜 p) :
    MHasWeakExtDeriv (J.prod I) (O ×ˢ B) (wedgeProd hg hν hμ η u) (wedgeProd hg hν hμ η' u) := by
  refine mhasWeakExtDeriv_prodForm (G := fun _ => 𝕜) (κ' := fun q' _ =>
    Function.update (fun q => (0 : LpForm J 𝕜 q 2 ν)) (q + 1) η' q')
    (fun p' c => (mem_l2Closed_iff hμ).1 (closed_family hu p' c))
    (fun _ => Function.update_of_ne (by lia) _ _) (fun q' _ => ?_) (p + q)
  by_cases hq : q' = q
  · subst hq
    rw [Function.update_self, Function.update_self]
    exact hη
  · rw [Function.update_of_ne hq, Function.update_of_ne (by lia)]
    exact (mem_weakGraph_iff (𝕜 := 𝕜) hν).1 (Submodule.zero_mem _)

theorem wedgeProd_mem_l2Closed {η : LpForm J 𝕜 q 2 ν} (hη : η ∈ l2Closed J 𝕜 ν O 𝕜 q)
    {u : LpForm I F p 2 μ} (hu : u ∈ l2Closed I F μ B 𝕜 p) :
    wedgeProd hg hν hμ η u ∈ l2Closed (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 (p + q) := by
  refine prodForm_mem_l2Closed (hg := hg) (hν := hν) (hμ := hμ) (G := fun _ => 𝕜)
    (k := fun p' => ContinuousLinearMap.toSpanSingleton 𝕜
      (Function.update (fun p => (0 : LpForm I F p 2 μ)) p u p'))
    (κ := fun q' _ => Function.update (fun q => (0 : LpForm J 𝕜 q 2 ν)) q η q')
    (fun p' c => closed_family hu p' c) (fun q' _ => ?_) (p + q)
  by_cases hq : q' = q
  · subst hq
    rwa [Function.update_self]
  · rw [Function.update_of_ne hq]
    exact Submodule.zero_mem _

/-- **The product with a class that is not zero.** Let `u` be closed on `B` and not a limit of exact
forms. Then `η ∧ u` is exact on `O × B`, with a primitive in `L²`, if and only if `η` is exact on
`O`. Nothing is assumed on `O`, for example that the exact forms are closed in `L²`. -/
theorem wedgeProd_mem_l2Exact_iff {η : LpForm J 𝕜 q 2 ν} {u : LpForm I F p 2 μ}
    (hu : u ∈ l2Closed I F μ B 𝕜 p) (hu' : u ∉ (l2Exact I F μ B 𝕜 p).topologicalClosure) :
    wedgeProd hg hν hμ η u ∈ l2Exact (J.prod I) F (ν.prod μ) (O ×ˢ B) 𝕜 (p + q) ↔
      η ∈ l2Exact J 𝕜 ν O 𝕜 q := by
  constructor
  · intro h
    let K := (l2Exact I F μ B 𝕜 p).topologicalClosure
    have hK : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let v := u - K.starProjection u
    have hv : v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal u
    have hv0 : ⟪v, u⟫_𝕜 ≠ 0 := by
      have h1 : ⟪v, u⟫_𝕜 = ⟪v, v⟫_𝕜 := by
        refine (sub_eq_zero.1 ?_)
        rw [← inner_sub_right, sub_sub_cancel]
        exact (Submodule.mem_orthogonal' _ _).1 hv _ (Submodule.starProjection_apply_mem _ _)
      rw [h1, inner_self_ne_zero]
      exact fun h2 => hu' ((sub_eq_zero.1 h2) ▸ Submodule.starProjection_apply_mem _ _)
    let C : ∀ p', LpForm I F p' 2 μ →L[𝕜] 𝕜 := Function.update (fun _ => 0) p (innerSL 𝕜 v)
    have hC : ∀ p', ∀ z ∈ l2Exact I F μ B 𝕜 p', C p' z = 0 := by
      intro p' z hz
      by_cases hp : p' = p
      · subst hp
        rw [show C p' = innerSL 𝕜 v from Function.update_self _ _ _]
        exact (Submodule.mem_orthogonal' _ _).1 hv z (Submodule.le_topologicalClosure _ hz)
      · rw [show C p' = 0 from Function.update_of_ne hp _ _]
        rfl
    have h1 := mapValues_component_mem_l2Exact (hg := hg) (hν := hν) (hμ := hμ) (G := fun _ => 𝕜)
      hC h q p
    rw [component_wedgeProd, ← mapValues_comp] at h1
    have h2 : C p ∘L ContinuousLinearMap.toSpanSingleton 𝕜 u =
        ⟪v, u⟫_𝕜 • ContinuousLinearMap.id 𝕜 𝕜 := by
      rw [show C p = innerSL 𝕜 v from Function.update_self _ _ _]
      ext
      simp
    rw [h2, mapValues_smul_apply, mapValues_id] at h1
    exact (Submodule.smul_mem_iff _ hv0).1 h1
  · intro h
    refine prodForm_mem_l2Exact (hg := hg) (hν := hν) (hμ := hμ) (G := fun _ => 𝕜)
      (k := fun p' => ContinuousLinearMap.toSpanSingleton 𝕜
        (Function.update (fun p => (0 : LpForm I F p 2 μ)) p u p'))
      (κ := fun q' _ => Function.update (fun q => (0 : LpForm J 𝕜 q 2 ν)) q η q')
      (fun p' c => closed_family hu p' c) (fun q' _ => ?_) (p + q)
    by_cases hq : q' = q
    · subst hq
      rwa [Function.update_self]
    · rw [Function.update_of_ne hq]
      exact Submodule.zero_mem _

end LpForm
