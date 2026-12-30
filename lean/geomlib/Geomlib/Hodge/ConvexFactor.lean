/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.ConvexCone
import Geomlib.Hodge.Kunneth
import Geomlib.Manifold.L2.ProductWedge

/-!
# The product with a bounded convex open set

Let `Ω` be a bounded convex open set of a Euclidean space `V` and `N` any manifold, for example an
incomplete one with a metric that is only continuous. The averaged cone operator on `Ω`
(`IsConvexMean.coneLp`) acts on the components of the `L²` forms on `N × Ω`. It gives a homotopy
between the identity and the operator `u ↦ pr₁^* (P u)`, where `P u` is the mean of `u` over `Ω`
without the components that contain a differential of `V`. All operators are bounded in `L²`, with
constants that do not depend on `N`, and there is no loss of domain.

The theorem `LpForm.kunnethEquiv` has the hypothesis that the closed forms `k p g` on `Ω` have the
coefficients `g`. Here the coefficients are zero in positive degrees, so the cohomology of `N × Ω`
is computed directly.

## Main definitions

* `IsConvexMean.fibreMean`: the operator `P`.
* `IsConvexMean.pullbackFst`: the pullback `pr₁^*` of `L²` forms.
* `IsConvexMean.coneProd`: the homotopy `T`.

## Main results

* `IsConvexMean.mhasWeakExtDeriv_coneProd`: `d (T u) = u - pr₁^* (P u) - T (d u)`.
* `IsConvexMean.mem_l2Exact_iff_fibreMean`: a closed form `u` in `L²` is exact if and only if `P u`
  is exact.
* `IsConvexMean.l2CohomologyEquiv`: **the `L²` cohomology of `N × Ω` is the `L²` cohomology of
  `N`.**
* `exists_homotopy_of_convex`: the homotopy for the mean over a compact set `B ⊆ Ω` of positive
  volume, with explicit constants, in terms of integrals and pullbacks only.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : Type*} [NormedAddCommGroup F] {n : ℕ} {O : Set N}
  [RiemannianBundle (fun y : N => TangentSpace J y)]
  [FiniteDimensional ℝ E'] [MeasurableSpace N] [BorelSpace N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N]
  [RiemannianBundle (fun z : N × V => TangentSpace (J.prod 𝓘(ℝ, V)) z)]
  [InnerProductSpace ℝ F]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle (E' × V) (fun z : N × V => TangentSpace (J.prod 𝓘(ℝ, V)) z)]
  [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {ν : Measure N} [MeasurableSpace E'] [BorelSpace E']
  {ρ : Measure V} {Ω B : Set V} {S R : ℝ≥0}

open LpForm

namespace IsConvexMean

variable (F n 𝕜) in
/-- **The mean over the convex factor**: `(P u)(y; b) = ∫ u (y, x; (b, 0)) dρ(x)`. -/
noncomputable def fibreMean (h : IsConvexMean ρ Ω B S R) (hg : IsProdMetric J N 𝓘(ℝ, V) V)
    (hν : IsLocallyHaarOn J O ν) :
    LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω)) →L[𝕜] LpForm J F n 2 ν :=
  mapValues (h.meanLp F 𝕜) ∘L component 𝕜 hg hν h.isLocallyHaarOn n 0

variable (F n 𝕜) in
/-- **The pullback `pr₁^* κ`** of a form in `L²` on `N` to `N × Ω`. -/
noncomputable def pullbackFst (h : IsConvexMean ρ Ω B S R) (hg : IsProdMetric J N 𝓘(ℝ, V) V)
    (hν : IsLocallyHaarOn J O ν) (κ : LpForm J F n 2 ν) :
    LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω)) :=
  prodForm hg hν h.isLocallyHaarOn (h.incl F 𝕜)
    (fun q _ => Function.update (fun q => (0 : LpForm J F q 2 ν)) n κ q) n

variable (F n 𝕜) in
/-- **The averaged cone operator along the convex factor**, `(-1) ^ q (1 ⊗ T)` on the components of
bidegree `(q, p + 1)`. -/
noncomputable def coneProd (h : IsConvexMean ρ Ω B S R) (hg : IsProdMetric J N 𝓘(ℝ, V) V)
    (hν : IsLocallyHaarOn J O ν) :
    LpForm (J.prod 𝓘(ℝ, V)) F (n + 1) 2 (ν.prod (volume.restrict Ω)) →L[𝕜]
      LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω)) :=
  prodHomotopy n hg hν h.isLocallyHaarOn h.isLocallyHaarOn fun p => h.coneLp F p 𝕜

variable (h : IsConvexMean ρ Ω B S R) (hg : IsProdMetric J N 𝓘(ℝ, V) V)
  (hν : IsLocallyHaarOn J O ν)

/-- The formula for `P u` in terms of the values of `u`. -/
theorem coeFn_fibreMean (u : LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω))) :
    ∀ᵐ y ∂ν, ∀ b : Fin n → TangentSpace J y, h.fibreMean F n 𝕜 hg hν u y b =
      ∫ x, u (y, x) (fun k => (show TangentSpace (J.prod 𝓘(ℝ, V)) (y, x) from
        ((b k, 0) : E' × V))) ∂ρ := by
  have h1 := coeFn_mapValues (h.meanLp F 𝕜) (component 𝕜 hg hν h.isLocallyHaarOn n 0 u)
  filter_upwards [h1, coeFn_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := h.isLocallyHaarOn)
    (add_zero n) u] with y h2 h3 b
  refine (congrArg (fun T : TangentSpace J y [⋀^Fin n]→L[ℝ] F => T b) h2).trans ?_
  refine (h.meanLp_apply _).trans (integral_congr_ae ?_)
  filter_upwards [h.ae_of_ae (h3 b)] with x h4
  refine (congrArg (fun T : V [⋀^Fin 0]→L[ℝ] F => T ![]) h4).trans ?_
  refine congrArg (u (y, x)) (funext fun k => ?_)
  exact Fin.append_left (fun i => ((b i, 0) : E' × V)) (fun i : Fin 0 => ((0, ![] i) : E' × V)) k

/-- `pullbackFst κ` is the pullback of `κ` under the first projection. -/
theorem coeFn_pullbackFst (κ : LpForm J F n 2 ν) :
    ∀ᵐ z ∂(ν.prod (volume.restrict Ω)), h.pullbackFst F n 𝕜 hg hν κ z =
      mpullbackForm (J.prod 𝓘(ℝ, V)) J Prod.fst κ z := by
  have := h.isFiniteMeasure
  have := hν.sigmaFinite
  refine ae_eq_of_formBidegree (LpForm.aestronglyMeasurable _)
    (AEStronglyMeasurableForm.mpullbackForm_fst (LpForm.aestronglyMeasurable κ))
    fun q p hqp => ?_
  have h1 := coeFn_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := h.isLocallyHaarOn) hqp
    (h.pullbackFst F n 𝕜 hg hν κ)
  rw [pullbackFst, component_prodForm hqp] at h1
  cases p with
  | zero =>
    obtain rfl : q = n := hqp
    rw [Function.update_self] at h1
    filter_upwards [h1, coeFn_mapValues (h.incl F 𝕜 0) κ] with y h2 h3 b
    filter_upwards [h2 b, h.flat_constLp (𝕜 := 𝕜) (κ y b)] with m h4 h5
    have h6 : formBidegree (add_zero q) (mpullbackForm (J.prod 𝓘(ℝ, V)) J Prod.fst κ) y m b =
        ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (κ y b) :=
      ContinuousAlternatingMap.ext fun a => formBidegree_mpullbackForm_fst κ y m b a
    refine h4.symm.trans (Eq.trans ?_ (h5.trans h6.symm))
    exact congrArg (fun T : TangentSpace J y [⋀^Fin q]→L[ℝ]
      LpForm 𝓘(ℝ, V) F 0 2 (volume.restrict Ω) => (T b).flat m) h3
  | succ p =>
    have h2 : mapValues (h.incl F 𝕜 (p + 1))
        (Function.update (fun q => (0 : LpForm J F q 2 ν)) n κ q) = 0 :=
      norm_le_zero_iff.1 ((norm_mapValues_le _ _).trans_eq (by rw [incl, norm_zero, zero_mul]))
    rw [h2] at h1
    filter_upwards [h1, LpForm.coeFn_zero (I := J) (n := q) (p := 2) (μ := ν)
      (F := LpForm 𝓘(ℝ, V) F (p + 1) 2 (volume.restrict Ω))] with y h3 h4 b
    filter_upwards [h3 b, LpForm.coeFn_zero (I := 𝓘(ℝ, V)) (F := F) (n := p + 1) (p := 2)
      (μ := volume.restrict Ω)] with m h5 h6
    have h7 : formBidegree hqp (mpullbackForm (J.prod 𝓘(ℝ, V)) J Prod.fst κ) y m b = 0 :=
      congrArg (fun T : TangentSpace J y [⋀^Fin q]→L[ℝ] V [⋀^Fin (p + 1)]→L[ℝ] F => T b)
        (formBidegree_mpullbackForm_fst_of_ne hqp (Nat.succ_ne_zero p) κ y m)
    refine h5.symm.trans (Eq.trans ?_ (h6.trans h7.symm))
    exact congrArg (fun T : TangentSpace J y [⋀^Fin q]→L[ℝ]
      LpForm 𝓘(ℝ, V) F (p + 1) 2 (volume.restrict Ω) => T b m) h4

theorem fibreMean_pullbackFst (κ : LpForm J F n 2 ν) :
    h.fibreMean F n 𝕜 hg hν (h.pullbackFst F n 𝕜 hg hν κ) = κ := by
  rw [fibreMean, ContinuousLinearMap.comp_apply, pullbackFst, component_prodForm (add_zero n),
    Function.update_self, ← mapValues_comp]
  convert mapValues_id κ
  exact ContinuousLinearMap.ext fun c => h.meanLp_constLp c

/-- **`P` is a chain map.** -/
theorem mhasWeakExtDeriv_fibreMean
    {u : LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω))}
    {v : LpForm (J.prod 𝓘(ℝ, V)) F (n + 1) 2 (ν.prod (volume.restrict Ω))}
    (huv : MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ Ω) u v) :
    MHasWeakExtDeriv J O (h.fibreMean F n 𝕜 hg hν u) (h.fibreMean F (n + 1) 𝕜 hg hν v) := by
  exact mhasWeakExtDeriv_mapValues_component (C := h.coeff F 𝕜) (fun _ _ _ _ => rfl) huv n 0

/-- **The pullback commutes with `d`.** -/
theorem mhasWeakExtDeriv_pullbackFst {κ : LpForm J F n 2 ν} {κ' : LpForm J F (n + 1) 2 ν}
    (hκ : MHasWeakExtDeriv J O κ κ') : MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ Ω)
      (h.pullbackFst F n 𝕜 hg hν κ) (h.pullbackFst F (n + 1) 𝕜 hg hν κ') := by
  refine mhasWeakExtDeriv_prodForm (fun p c => (mem_l2Closed_iff h.isLocallyHaarOn).1
    (h.mem_l2Closed_incl p c)) (fun _ => Function.update_of_ne (by lia) _ _) (fun q _ => ?_) n
  by_cases hq : q = n
  · subst hq
    rw [Function.update_self, Function.update_self]
    exact hκ
  · rw [Function.update_of_ne hq, Function.update_of_ne (by lia)]
    exact (mem_weakGraph_iff (𝕜 := 𝕜) hν).1 (Submodule.zero_mem _)

theorem norm_fibreMean_le : ‖h.fibreMean F n 𝕜 hg hν‖ ≤ √S := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine (norm_mapValues_le _ _).trans ?_
  gcongr
  · exact h.norm_meanLp_le
  · exact norm_component_le u n 0

theorem norm_coneProd_le :
    ‖h.coneProd F n 𝕜 hg hν‖ ≤ R * √(2 ^ finrank ℝ V * (1 + S * (volume Ω).toReal)) :=
  norm_prodHomotopy_le _ (by positivity) fun _ _ => h.norm_coneLp_le

/-- The part of `u` that the homotopy does not see. -/
private theorem prodForm_incl_coeff
    (u : LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω))) :
    prodMap n hg hν h.isLocallyHaarOn h.isLocallyHaarOn
        (fun p => ContinuousLinearMap.id 𝕜 _ - h.incl F 𝕜 p ∘L h.coeff F 𝕜 p) u =
      u - h.pullbackFst F n 𝕜 hg hν (h.fibreMean F n 𝕜 hg hν u) := by
  rw [prodMap_sub_comp, prodMap_id]
  refine congrArg (u - ·) (ext_component (𝕜 := 𝕜) (hg := hg) (hν := hν) (hμ := h.isLocallyHaarOn)
    fun q p hqp => ?_)
  rw [pullbackFst, component_prodForm hqp, component_prodForm hqp]
  cases p with
  | zero =>
    obtain rfl : q = n := hqp
    rw [Function.update_self]
    rfl
  | succ p =>
    have h1 (θ : LpForm J F q 2 ν) : mapValues (h.incl F 𝕜 (p + 1)) θ = 0 :=
      norm_le_zero_iff.1 ((norm_mapValues_le _ _).trans_eq (by rw [incl, norm_zero, zero_mul]))
    rw [h1, h1]

/-- **The homotopy**: `d (T u) = u - pr₁^* (P u) - T (d u)`. -/
theorem mhasWeakExtDeriv_coneProd
    {u : LpForm (J.prod 𝓘(ℝ, V)) F (n + 1) 2 (ν.prod (volume.restrict Ω))}
    {v : LpForm (J.prod 𝓘(ℝ, V)) F (n + 2) 2 (ν.prod (volume.restrict Ω))}
    (huv : MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ Ω) u v) :
    MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ Ω) (h.coneProd F n 𝕜 hg hν u)
      (u - h.pullbackFst F (n + 1) 𝕜 hg hν (h.fibreMean F (n + 1) 𝕜 hg hν u) -
        h.coneProd F (n + 1) 𝕜 hg hν v :
          LpForm (J.prod 𝓘(ℝ, V)) F (n + 1) 2 (ν.prod (volume.restrict Ω))) := by
  have h1 := mhasWeakExtDeriv_prodHomotopy hg hν h.isLocallyHaarOn h.isLocallyHaarOn
    (h.isHomotopy_coneLp (F := F) (𝕜 := 𝕜)) huv
  rwa [prodForm_incl_coeff] at h1

/-- The homotopy in degree 0: `u = pr₁^* (P u) + T (d u)`. -/
theorem eq_pullbackFst_add {u : LpForm (J.prod 𝓘(ℝ, V)) F 0 2 (ν.prod (volume.restrict Ω))}
    {v : LpForm (J.prod 𝓘(ℝ, V)) F 1 2 (ν.prod (volume.restrict Ω))}
    (huv : MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ Ω) u v) :
    u = h.pullbackFst F 0 𝕜 hg hν (h.fibreMean F 0 𝕜 hg hν u) + h.coneProd F 0 𝕜 hg hν v := by
  have h1 := prodHomotopy_zero hg hν h.isLocallyHaarOn h.isLocallyHaarOn
    (h.isHomotopy_coneLp (F := F) (𝕜 := 𝕜)) huv
  rw [prodForm_incl_coeff] at h1
  rw [coneProd, h1, add_sub_cancel]

/-! ### Cohomology -/

theorem fibreMean_mem_l2Closed {u : LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω))}
    (hu : u ∈ l2Closed (J.prod 𝓘(ℝ, V)) F (ν.prod (volume.restrict Ω)) (O ×ˢ Ω) 𝕜 n) :
    h.fibreMean F n 𝕜 hg hν u ∈ l2Closed J F ν O 𝕜 n :=
  mapValues_component_mem_l2Closed h.coeff_eq_zero hu n 0

theorem pullbackFst_mem_l2Closed {κ : LpForm J F n 2 ν} (hκ : κ ∈ l2Closed J F ν O 𝕜 n) :
    h.pullbackFst F n 𝕜 hg hν κ ∈
      l2Closed (J.prod 𝓘(ℝ, V)) F (ν.prod (volume.restrict Ω)) (O ×ˢ Ω) 𝕜 n := by
  refine prodForm_mem_l2Closed h.mem_l2Closed_incl (fun q _ => ?_) n
  by_cases hq : q = n
  · subst hq
    rwa [Function.update_self]
  · rw [Function.update_of_ne hq]
    exact Submodule.zero_mem _

theorem pullbackFst_mem_l2Exact {κ : LpForm J F n 2 ν} (hκ : κ ∈ l2Exact J F ν O 𝕜 n) :
    h.pullbackFst F n 𝕜 hg hν κ ∈
      l2Exact (J.prod 𝓘(ℝ, V)) F (ν.prod (volume.restrict Ω)) (O ×ˢ Ω) 𝕜 n := by
  refine prodForm_mem_l2Exact h.mem_l2Closed_incl (fun q _ => ?_) n
  by_cases hq : q = n
  · subst hq
    rwa [Function.update_self]
  · rw [Function.update_of_ne hq]
    exact Submodule.zero_mem _

/-- A closed form `u` is the sum of `pr₁^* (P u)` and of an exact form. -/
theorem sub_pullbackFst_mem_l2Exact
    {u : LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω))}
    (hu : u ∈ l2Closed (J.prod 𝓘(ℝ, V)) F (ν.prod (volume.restrict Ω)) (O ×ˢ Ω) 𝕜 n) :
    u - h.pullbackFst F n 𝕜 hg hν (h.fibreMean F n 𝕜 hg hν u) ∈
      l2Exact (J.prod 𝓘(ℝ, V)) F (ν.prod (volume.restrict Ω)) (O ×ˢ Ω) 𝕜 n := by
  have h1 := (mem_l2Closed_iff_zero (hν.prod h.isLocallyHaarOn)).1 hu
  cases n with
  | zero =>
    rw [mem_l2Exact_zero, sub_eq_zero]
    exact (h.eq_pullbackFst_add hg hν h1).trans (by rw [map_zero, add_zero])
  | succ n =>
    have h2 := h.mhasWeakExtDeriv_coneProd (𝕜 := 𝕜) hg hν h1
    rw [map_zero, sub_zero] at h2
    exact (mem_l2Exact_succ (hν.prod h.isLocallyHaarOn)).2 ⟨_, h2⟩

/-- **A closed form in `L²` on `N × Ω` is exact if and only if its mean over `Ω` is exact on
`N`.** -/
theorem mem_l2Exact_iff_fibreMean
    {u : LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω))}
    (hu : u ∈ l2Closed (J.prod 𝓘(ℝ, V)) F (ν.prod (volume.restrict Ω)) (O ×ˢ Ω) 𝕜 n) :
    u ∈ l2Exact (J.prod 𝓘(ℝ, V)) F (ν.prod (volume.restrict Ω)) (O ×ˢ Ω) 𝕜 n ↔
      h.fibreMean F n 𝕜 hg hν u ∈ l2Exact J F ν O 𝕜 n := by
  refine ⟨fun h1 => mapValues_component_mem_l2Exact (𝕜 := 𝕜) (hg := hg) (hν := hν)
    (hμ := h.isLocallyHaarOn) (C := h.coeff F 𝕜) h.coeff_eq_zero h1 n 0, fun h1 => ?_⟩
  have h2 := Submodule.add_mem _ (h.sub_pullbackFst_mem_l2Exact hg hν hu)
    (h.pullbackFst_mem_l2Exact hg hν h1)
  rwa [sub_add_cancel] at h2

variable (F n 𝕜) in
/-- **The `L²` cohomology of `N × Ω` is the `L²` cohomology of `N`**, for a bounded convex open set
`Ω` of a Euclidean space, by `[u] ↦ [P u]`. Nothing is assumed on `N`. -/
noncomputable def l2CohomologyEquiv :
    L2Cohomology (J.prod 𝓘(ℝ, V)) F (ν.prod (volume.restrict Ω)) (O ×ˢ Ω) 𝕜 n ≃ₗ[𝕜]
      L2Cohomology J F ν O 𝕜 n :=
  LinearEquiv.ofBijective (kunnethMap hg hν h.isLocallyHaarOn h.coeff_eq_zero n n 0) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
      obtain ⟨u, hu, rfl⟩ := L2Cohomology.exists_mk c
      rw [kunnethMap_mk, L2Cohomology.mk_eq_zero] at hc
      exact (L2Cohomology.mk_eq_zero hu).2 ((h.mem_l2Exact_iff_fibreMean hg hν hu).2 hc)
    · intro c
      obtain ⟨κ, hκ, rfl⟩ := L2Cohomology.exists_mk c
      refine ⟨L2Cohomology.mk _ (h.pullbackFst_mem_l2Closed hg hν hκ), ?_⟩
      rw [kunnethMap_mk, L2Cohomology.mk_eq_mk]
      have h1 := h.fibreMean_pullbackFst (𝕜 := 𝕜) hg hν κ
      have h2 : mapValues (h.coeff F 𝕜 0) (component 𝕜 hg hν h.isLocallyHaarOn n 0
          (h.pullbackFst F n 𝕜 hg hν κ)) - κ = 0 := sub_eq_zero.2 h1
      rw [h2]
      exact Submodule.zero_mem _

/-- The class of `u` goes to the class of its mean over the fibres. -/
theorem l2CohomologyEquiv_mk {u : LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω))}
    (hu : u ∈ l2Closed (J.prod 𝓘(ℝ, V)) F (ν.prod (volume.restrict Ω)) (O ×ˢ Ω) 𝕜 n) :
    h.l2CohomologyEquiv F n 𝕜 hg hν (L2Cohomology.mk u hu) =
      L2Cohomology.mk (h.fibreMean F n 𝕜 hg hν u) (h.fibreMean_mem_l2Closed hg hν hu) :=
  kunnethMap_mk h.coeff_eq_zero hu n 0

end IsConvexMean

/-! ### The mean over a compact set -/

/-- The normalised volume of a compact set `B` of positive volume. -/
theorem isConvexMean_cond (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hB : IsCompact B) (hBΩ : B ⊆ Ω)
    (hB0 : volume B ≠ 0) (hR : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ R) :
    IsConvexMean (ProbabilityTheory.cond volume B) Ω B (volume B).toNNReal⁻¹ R where
  isProbabilityMeasure := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hB0
    hB.measure_lt_top.ne
  isOpen := hΩ
  convex := hc
  isCompact := hB
  subset := hBΩ
  ae_mem := ProbabilityTheory.ae_cond_mem hB.measurableSet
  le_smul := by
    have h1 : ((volume B).toNNReal⁻¹ : ℝ≥0) • (volume : Measure V) = (volume B)⁻¹ • volume := by
      rw [ENNReal.smul_def, ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.2
        ⟨hB0, hB.measure_lt_top.ne⟩), ENNReal.coe_toNNReal hB.measure_lt_top.ne]
    rw [h1, ProbabilityTheory.cond]
    refine Measure.le_iff'.2 fun s => ?_
    rw [_root_.smul_apply, _root_.smul_apply]
    exact _root_.smul_le_smul_left _ (Measure.restrict_le_self s)
  norm_sub_le := hR

/-- **The product with a bounded convex open set.** Let `Ω` be a bounded convex open set of a
Euclidean space `V` of dimension `m`, with diameter at most `R`, and `B` a compact subset of
positive volume. There are bounded operators `T` of degree `-1` on the `L²` forms on `N × Ω` and
bounded operators `P` to the forms on `N`, with

`d (T u) = u - pr₁^* (P u) - T (d u)`,

`P u` is the mean of `u` over `B`, without the components that contain a differential of `V`, and
`d (P u) = P (d u)`. The norms are at most `R √(2 ^ m (1 + |Ω| / |B|))` and `1 / √|B|`. They do not
depend on `N`. -/
theorem exists_homotopy_of_convex (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hB : IsCompact B)
    (hBΩ : B ⊆ Ω) (hB0 : volume B ≠ 0) (hR : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ R)
    (hg : IsProdMetric J N 𝓘(ℝ, V) V) (hν : IsLocallyHaarOn J O ν) :
    ∃ (T : ∀ n, LpForm (J.prod 𝓘(ℝ, V)) F (n + 1) 2 (ν.prod (volume.restrict Ω)) →L[𝕜]
        LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω)))
      (P : ∀ n, LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω)) →L[𝕜]
        LpForm J F n 2 ν)
      (Q : ∀ n, LpForm J F n 2 ν → LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω))),
      (∀ n, ‖T n‖ ≤ R * √(2 ^ finrank ℝ V * (1 + (volume Ω).toReal / (volume B).toReal))) ∧
      (∀ n, ‖P n‖ ≤ (√(volume B).toReal)⁻¹) ∧
      (∀ n u, ∀ᵐ y ∂ν, ∀ b : Fin n → TangentSpace J y, P n u y b =
        ⨍ x in B, u (y, x) fun k => (show TangentSpace (J.prod 𝓘(ℝ, V)) (y, x) from
          ((b k, 0) : E' × V))) ∧
      (∀ n κ, ∀ᵐ z ∂(ν.prod (volume.restrict Ω)),
        Q n κ z = mpullbackForm (J.prod 𝓘(ℝ, V)) J Prod.fst κ z) ∧
      (∀ n (u : LpForm (J.prod 𝓘(ℝ, V)) F n 2 (ν.prod (volume.restrict Ω)))
        (v : LpForm (J.prod 𝓘(ℝ, V)) F (n + 1) 2 (ν.prod (volume.restrict Ω))),
        MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ Ω) u v →
        MHasWeakExtDeriv J O (P n u) (P (n + 1) v)) ∧
      (∀ n (u : LpForm (J.prod 𝓘(ℝ, V)) F (n + 1) 2 (ν.prod (volume.restrict Ω)))
        (v : LpForm (J.prod 𝓘(ℝ, V)) F (n + 2) 2 (ν.prod (volume.restrict Ω))),
        MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ Ω) u v →
          MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ Ω) (T n u)
            (u - Q (n + 1) (P (n + 1) u) - T (n + 1) v :
              LpForm (J.prod 𝓘(ℝ, V)) F (n + 1) 2 (ν.prod (volume.restrict Ω)))) ∧
      ∀ (u : LpForm (J.prod 𝓘(ℝ, V)) F 0 2 (ν.prod (volume.restrict Ω)))
        (v : LpForm (J.prod 𝓘(ℝ, V)) F 1 2 (ν.prod (volume.restrict Ω))),
        MHasWeakExtDeriv (J.prod 𝓘(ℝ, V)) (O ×ˢ Ω) u v → u = Q 0 (P 0 u) + T 0 v := by
  have h := isConvexMean_cond hΩ hc hB hBΩ hB0 hR
  refine ⟨fun n => h.coneProd F n 𝕜 hg hν, fun n => h.fibreMean F n 𝕜 hg hν,
    fun n => h.pullbackFst F n 𝕜 hg hν, fun n => (h.norm_coneProd_le hg hν).trans_eq ?_,
    fun n => (h.norm_fibreMean_le hg hν).trans_eq ?_, fun n u => ?_,
    fun n κ => h.coeFn_pullbackFst hg hν κ, fun n u v => h.mhasWeakExtDeriv_fibreMean hg hν,
    fun n u v => h.mhasWeakExtDeriv_coneProd hg hν, fun u v => h.eq_pullbackFst_add hg hν⟩
  · rw [NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal, div_eq_inv_mul]
  · rw [NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal, Real.sqrt_inv]
  · filter_upwards [h.coeFn_fibreMean (𝕜 := 𝕜) hg hν u] with y hy b
    exact (hy b).trans (setAverage_eq' _ _ _).symm
