/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.WeakExtDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-!
# Forms of class `C^k` on a manifold and the exterior derivative

`ContMDiffFormOn I k ω U` says that the form `ω` is of class `C^k` on `U`: its expression in every
smooth chart is. `mextDeriv I ω` is the exterior derivative of `ω`, defined at `x` through Mathlib's
chart at `x`.

## Main statements

* `contMDiffFormOn_iff_section`: on an open set, `ω` is of class `C^k` if and only if it is of class
  `C^k` as a section of Mathlib's bundle of alternating maps.
* `formInChart_mextDeriv`: in every smooth chart `mextDeriv` is Mathlib's `extDeriv`.
* `mextDeriv_smul`: the product rule `d(χ ω) = dχ ∧ ω + χ dω`.
* `mextDeriv_mextDeriv`: `d d = 0`.
* `mextDeriv_mpullbackForm`: `d(f^* ω) = f^* dω`.
* `MHasWeakExtDeriv.of_contMDiffFormOn`: for a `C^1` form the weak exterior derivative is
  `mextDeriv`.
* `IsTestForm`: smooth forms with compact support in an open set; `isTestForm_ofChart` gives
  examples.
-/

open Set Filter MeasureTheory Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e e' : OpenPartialHomeomorph M E}
  {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {U V : Set M} {k l : WithTop ℕ∞} {x : M}

/-! ### Regularity at a point, in charts -/

/-- The expressions of a form in two charts, near a point of both charts. -/
theorem formInChart_eventuallyEq (he : IsSmoothChart I e) (he' : IsSmoothChart I e')
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    formInChart I e' ω =ᶠ[𝓝 (e' x)] formPullback (e ∘ e'.symm) (formInChart I e ω) := by
  filter_upwards [(isOpen_chartSet e' e.open_source).mem_nhds (mem_chartSet_of_mem hx' hx)]
    with y hy using formInChart_eq_formPullback he he' ω hy

private theorem contDiffAt_transition (he : IsSmoothChart I e) (he' : IsSmoothChart I e')
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) : ContDiffAt ℝ ∞ (e ∘ e'.symm) (e' x) :=
  (he.contDiffOn_transition he').contDiffAt
    ((isOpen_chartSet e' e.open_source).mem_nhds (mem_chartSet_of_mem hx' hx))

private theorem add_one_le (hk : k ≤ ∞) : k + 1 ≤ ∞ := by
  lift k to ℕ∞ using fun h => by simp [h] at hk
  exact_mod_cast le_top

/-- Whether a form is of class `C^k` at a point does not depend on the chart, for `k ≤ ∞`. -/
theorem contDiffAt_formInChart_iff (he : IsSmoothChart I e) (he' : IsSmoothChart I e')
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (hk : k ≤ ∞) :
    ContDiffAt ℝ k (formInChart I e ω) (e x) ↔ ContDiffAt ℝ k (formInChart I e' ω) (e' x) := by
  suffices ∀ {e e' : OpenPartialHomeomorph M E}, IsSmoothChart I e → IsSmoothChart I e' →
      x ∈ e.source → x ∈ e'.source → ContDiffAt ℝ k (formInChart I e ω) (e x) →
        ContDiffAt ℝ k (formInChart I e' ω) (e' x) from
    ⟨this he he' hx hx', this he' he hx' hx⟩
  intro e e' he he' hx hx' h
  refine ContDiffAt.congr_of_eventuallyEq ?_ (formInChart_eventuallyEq he he' ω hx hx')
  have hpt : (e ∘ e'.symm) (e' x) = e x := by simp [e'.left_inv hx']
  exact ContDiffAt.formPullback (by rwa [hpt]) (contDiffAt_transition he he' hx hx')
    (add_one_le hk)

/-- Whether a form is differentiable at a point does not depend on the chart. -/
theorem differentiableAt_formInChart_iff (he : IsSmoothChart I e) (he' : IsSmoothChart I e')
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    DifferentiableAt ℝ (formInChart I e ω) (e x) ↔
      DifferentiableAt ℝ (formInChart I e' ω) (e' x) := by
  suffices ∀ {e e' : OpenPartialHomeomorph M E}, IsSmoothChart I e → IsSmoothChart I e' →
      x ∈ e.source → x ∈ e'.source → DifferentiableAt ℝ (formInChart I e ω) (e x) →
        DifferentiableAt ℝ (formInChart I e' ω) (e' x) from
    ⟨this he he' hx hx', this he' he hx' hx⟩
  intro e e' he he' hx hx' h
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (formInChart_eventuallyEq he he' ω hx hx')
  have hpt : (e ∘ e'.symm) (e' x) = e x := by simp [e'.left_inv hx']
  exact DifferentiableAt.formPullback (by rwa [hpt])
    ((contDiffAt_transition he he' hx hx').of_le (by simp))

/-! ### Forms of class `C^k` -/

variable (I) in
/-- The form `ω` is of class `C^k` on `U`: its expression in every smooth chart is. This is meant
for `k ≤ ∞` and for smooth manifolds without boundary; compare `contMDiffFormOn_iff_section`. -/
def ContMDiffFormOn (k : WithTop ℕ∞) (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
    (U : Set M) : Prop :=
  ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e →
    ContDiffOn ℝ k (formInChart I e ω) (chartSet e U)

namespace ContMDiffFormOn

theorem contDiffAt (h : ContMDiffFormOn I k ω U) (hU : IsOpen U) (he : IsSmoothChart I e)
    (hx : x ∈ e.source) (hxU : x ∈ U) : ContDiffAt ℝ k (formInChart I e ω) (e x) :=
  (h e he).contDiffAt ((isOpen_chartSet e hU).mem_nhds (mem_chartSet_of_mem hx hxU))

/-- **One chart near every point is enough.** -/
theorem of_charts (hk : k ≤ ∞) (h : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph M E,
    IsSmoothChart I e ∧ x ∈ e.source ∧ ContDiffAt ℝ k (formInChart I e ω) (e x)) :
    ContMDiffFormOn I k ω U := by
  intro e' he' y hy
  obtain ⟨e, he, hx, hd⟩ := h (e'.symm y) hy.2
  have h1 := (contDiffAt_formInChart_iff he he' hx (e'.map_target hy.1) hk).1 hd
  rw [e'.right_inv hy.1] at h1
  exact h1.contDiffWithinAt

theorem mono (h : ContMDiffFormOn I k ω U) (hVU : V ⊆ U) : ContMDiffFormOn I k ω V :=
  fun e he => (h e he).mono (chartSet_mono e hVU)

theorem of_le (h : ContMDiffFormOn I k ω U) (hl : l ≤ k) : ContMDiffFormOn I l ω U :=
  fun e he => (h e he).of_le hl

theorem congr (h : ContMDiffFormOn I k ω U) (h' : ∀ x ∈ U, ω' x = ω x) :
    ContMDiffFormOn I k ω' U :=
  fun e he => (h e he).congr fun y hy => by simp only [formInChart, h' _ hy.2]

theorem zero : ContMDiffFormOn I k (fun x => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F)) U :=
  fun _ _ => contDiffOn_const (c := (0 : E [⋀^Fin n]→L[ℝ] F))

theorem add (h : ContMDiffFormOn I k ω U) (h' : ContMDiffFormOn I k ω' U) :
    ContMDiffFormOn I k (fun x => ω x + ω' x) U := fun e he => (h e he).add (h' e he)

theorem sub (h : ContMDiffFormOn I k ω U) (h' : ContMDiffFormOn I k ω' U) :
    ContMDiffFormOn I k (fun x => ω x - ω' x) U := fun e he => (h e he).sub (h' e he)

theorem neg (h : ContMDiffFormOn I k ω U) : ContMDiffFormOn I k (fun x => -ω x) U :=
  fun e he => (h e he).neg

/-- The product with a function of class `C^k`. -/
theorem smul (h : ContMDiffFormOn I k ω U) {χ : M → ℝ} (hχ : ContMDiffOn I 𝓘(ℝ, ℝ) k χ U)
    (hk : k ≤ ∞) : ContMDiffFormOn I k (fun x => χ x • ω x) U := fun e he =>
  (contMDiffOn_iff_contDiffOn.1 (hχ.comp ((he.contMDiffOn_symm.of_le hk).mono inter_subset_left)
    fun _ hy => hy.2)).smul (h e he)

/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (h : ContMDiffFormOn I k ω U) : ContMDiffFormOn I k (fun x => c • ω x) U :=
  fun e he => (h e he).const_smul c

end ContMDiffFormOn

/-! ### Differentiability at a point -/

variable (I) in
/-- The form `ω` is differentiable at `x`: its expression in Mathlib's chart at `x` is. By
`mdifferentiableFormAt_iff` every smooth chart may be used. -/
def MDifferentiableFormAt (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) : Prop :=
  DifferentiableAt ℝ (formInChart I (interiorChartAt I x) ω) (interiorChartAt I x x)

section manifold

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

theorem mdifferentiableFormAt_iff (he : IsSmoothChart I e) (hx : x ∈ e.source) :
    MDifferentiableFormAt I ω x ↔ DifferentiableAt ℝ (formInChart I e ω) (e x) :=
  differentiableAt_formInChart_iff (isSmoothChart_interiorChartAt x) he
    (mem_interiorChartAt_source x) hx

theorem ContMDiffFormOn.mdifferentiableFormAt (h : ContMDiffFormOn I k ω U) (hU : IsOpen U)
    (hk : k ≠ 0) (hx : x ∈ U) : MDifferentiableFormAt I ω x :=
  (h.contDiffAt hU (isSmoothChart_interiorChartAt x) (mem_interiorChartAt_source x)
    hx).differentiableAt hk

/-- **The link to Mathlib's bundle of alternating maps**: on an open set, `ω` is of class `C^k` if
and only if it is of class `C^k` as a section of this bundle. -/
theorem contMDiffFormOn_iff_section (hU : IsOpen U) (hk : k ≤ ∞) :
    ContMDiffFormOn I k ω U ↔
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] F)) k
        (fun x => TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] F)
          (E := fun x : M => TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M F x) x (ω x)) U := by
  have := IsManifold.of_le (I := I) (M := M) (m := 1) (n := ∞) (by simp)
  -- near `x`, the section in the trivialisation at `x` is the expression of `ω` in the chart at `x`
  have key : ∀ x : M, (fun z => (trivializationAt (E [⋀^Fin n]→L[ℝ] F)
      (fun x : M => TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M F x) x
        ⟨z, ω z⟩).2) =ᶠ[𝓝 x] formInChart I (interiorChartAt I x) ω ∘ interiorChartAt I x := by
    intro x
    filter_upwards [interiorChartAt_source_mem_nhds (I := I) x] with z hz
    have hr : range I ∈ 𝓝 (extChartAt I x z) :=
      mem_of_superset (isOpen_interior.mem_nhds hz.2)
        (interior_subset.trans (extChartAt_target_subset_range x))
    have h1 : (trivializationAt E (TangentSpace I) x).symmL ℝ z =
        mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x z) := by
      rw [TangentBundle.symmL_trivializationAt (interiorChartAt_source_subset x hz),
        mfderivWithin_of_mem_nhds hr]
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply, Function.comp_apply,
      formInChart_apply_chart (isSmoothChart_interiorChartAt x) hz]
    have h2 : ∀ w : F,
        (trivializationAt F (Bundle.Trivial M F) x).continuousLinearMapAt ℝ z w = w := fun w =>
      congrArg (fun L : F →L[ℝ] F => L w)
        (Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M F z)
    ext v
    refine (h2 _).trans (congrArg (ω z) (funext fun i => ?_))
    exact congrArg (fun L : E →L[ℝ] TangentSpace I z => L (v i)) h1
  have hsec : ∀ x ∈ U, (ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] F)) k
      (fun x => TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] F)
        (E := fun x : M => TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M F x) x (ω x)) x ↔
      ContDiffAt ℝ k (formInChart I (interiorChartAt I x) ω) (interiorChartAt I x x)) := by
    intro x hx
    have hx' := mem_interiorChartAt_source (I := I) x
    have hg := isSmoothChart_interiorChartAt (I := I) x
    rw [contMDiffAt_section_iff, (key x).contMDiffAt_iff]
    set g := interiorChartAt I x
    constructor
    · intro h
      have h1 : ContMDiffAt 𝓘(ℝ, E) I k g.symm (g x) :=
        (hg.contMDiffOn_symm.contMDiffAt (g.open_target.mem_nhds (g.map_source hx'))).of_le hk
      have h2 := ContMDiffAt.comp (g x) (by rwa [g.left_inv hx']) h1
      refine (contMDiffAt_iff_contDiffAt.1 h2).congr_of_eventuallyEq ?_
      filter_upwards [g.open_target.mem_nhds (g.map_source hx')] with y hy
      simp only [Function.comp_apply, g.right_inv hy]
    · intro h
      exact h.contMDiffAt.comp x
        ((hg.contMDiffOn.contMDiffAt (g.open_source.mem_nhds hx')).of_le hk)
  constructor
  · intro h x hx
    exact ((hsec x hx).2 (h.contDiffAt hU (isSmoothChart_interiorChartAt x)
      (mem_interiorChartAt_source x) hx)).contMDiffWithinAt
  · intro h
    exact ContMDiffFormOn.of_charts hk fun x hx => ⟨_, isSmoothChart_interiorChartAt x,
      mem_interiorChartAt_source x, (hsec x hx).1 (h.contMDiffAt (hU.mem_nhds hx))⟩

end manifold

/-! ### The exterior derivative -/

variable (I) in
/-- **The exterior derivative** of a form on a manifold. At the point `x` it is computed in
Mathlib's chart at `x`. By `formInChart_mextDeriv` every smooth chart may be used. Where the form is
not differentiable, the value is `0`. -/
noncomputable def mextDeriv (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F :=
  ofChart I (interiorChartAt I x) (extDeriv (formInChart I (interiorChartAt I x) ω)) x

theorem extDeriv_of_not_differentiableAt {ω : E → E [⋀^Fin n]→L[ℝ] F} {y : E}
    (h : ¬DifferentiableAt ℝ ω y) : extDeriv ω y = 0 := by
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F (fderiv ℝ ω y) = 0
  rw [fderiv_zero_of_not_differentiableAt h, map_zero]

section manifold

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **In every smooth chart `mextDeriv` is Mathlib's `extDeriv`.** There is no hypothesis on `ω`:
at the points where it is not differentiable both sides are `0`. -/
theorem formInChart_mextDeriv (he : IsSmoothChart I e)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) {y : E} (hy : y ∈ e.target) :
    formInChart I e (mextDeriv I ω) y = extDeriv (formInChart I e ω) y := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ e.source, e x = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
  have hx' := mem_interiorChartAt_source (I := I) x
  have hg := isSmoothChart_interiorChartAt (I := I) x
  set g := interiorChartAt I x with hgdef
  have hpt : (g ∘ e.symm) (e x) = g x := by simp [e.left_inv hx]
  have h1 : formInChart I e (mextDeriv I ω) (e x) =
      formInChart I e (ofChart I g (extDeriv (formInChart I g ω))) (e x) := by
    rw [formInChart_apply_chart_inj he hx]
    rfl
  rw [h1, formInChart_eq_formPullback hg he _ (mem_chartSet_of_mem hx hx'), formPullback, hpt,
    formInChart_ofChart hg _ (g.map_source hx'),
    (formInChart_eventuallyEq hg he ω hx' hx).extDeriv_eq]
  by_cases hd : DifferentiableAt ℝ (formInChart I g ω) (g x)
  · rw [extDeriv_formPullback (by rwa [hpt])
      ((contDiffAt_transition hg he hx' hx).of_le (by simp)), formPullback, hpt]
  · have hd' : ¬DifferentiableAt ℝ (formPullback (g ∘ e.symm) (formInChart I g ω)) (e x) := by
      rwa [← (formInChart_eventuallyEq hg he ω hx' hx).differentiableAt_iff,
        ← differentiableAt_formInChart_iff hg he hx' hx]
    rw [extDeriv_of_not_differentiableAt hd, extDeriv_of_not_differentiableAt hd']
    rfl

theorem mextDeriv_of_not_mdifferentiableFormAt (h : ¬MDifferentiableFormAt I ω x) :
    mextDeriv I ω x = 0 := by
  have hx := mem_interiorChartAt_source (I := I) x
  have hg := isSmoothChart_interiorChartAt (I := I) x
  rw [← formInChart_apply_chart_eq_zero hg hx, formInChart_mextDeriv hg _
    ((interiorChartAt I x).map_source hx)]
  exact extDeriv_of_not_differentiableAt h

/-- The value of `mextDeriv I ω` at `x` is determined in one smooth chart. -/
theorem mextDeriv_eq_iff (he : IsSmoothChart I e) (hx : x ∈ e.source)
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} :
    mextDeriv I ω x = η x ↔ extDeriv (formInChart I e ω) (e x) = formInChart I e η (e x) := by
  rw [← formInChart_apply_chart_inj he hx, formInChart_mextDeriv he _ (e.map_source hx)]

/-- `mextDeriv` is local. -/
theorem mextDeriv_congr (h : ∀ᶠ y in 𝓝 x, ω y = ω' y) : mextDeriv I ω x = mextDeriv I ω' x := by
  have hx := mem_interiorChartAt_source (I := I) x
  have hg := isSmoothChart_interiorChartAt (I := I) x
  set g := interiorChartAt I x
  rw [mextDeriv_eq_iff hg hx, formInChart_mextDeriv hg _ (g.map_source hx)]
  refine Filter.EventuallyEq.extDeriv_eq ?_
  have h1 : Tendsto g.symm (𝓝 (g x)) (𝓝 x) := by
    simpa [g.left_inv hx] using (g.continuousAt_symm (g.map_source hx)).tendsto
  filter_upwards [h1.eventually h] with y hy
  simp only [formInChart, hy]

/-- On a vector space `mextDeriv` is `extDeriv`. -/
@[simp]
theorem mextDeriv_eq_extDeriv (ω : E → E [⋀^Fin n]→L[ℝ] F) : mextDeriv 𝓘(ℝ, E) ω = extDeriv ω := by
  funext y
  have h := formInChart_mextDeriv (I := 𝓘(ℝ, E)) IsSmoothChart.refl ω (mem_univ y)
  rw [formInChart_refl] at h
  exact (congrFun (formInChart_refl _) y).symm.trans h

/-! ### Rules -/

@[simp]
theorem mextDeriv_zero :
    mextDeriv I (fun x : M => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F)) x = 0 := by
  have hx := mem_interiorChartAt_source (I := I) x
  refine (mextDeriv_eq_iff (η := fun _ => 0) (isSmoothChart_interiorChartAt x) hx).2 ?_
  rw [formInChart_zero, formInChart_zero, extDeriv, fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F)

theorem mextDeriv_add (h : MDifferentiableFormAt I ω x) (h' : MDifferentiableFormAt I ω' x) :
    mextDeriv I (fun x => ω x + ω' x) x = mextDeriv I ω x + mextDeriv I ω' x := by
  have hx := mem_interiorChartAt_source (I := I) x
  have hg := isSmoothChart_interiorChartAt (I := I) x
  have hy := (interiorChartAt I x).map_source hx
  refine (mextDeriv_eq_iff (η := fun x => mextDeriv I ω x + mextDeriv I ω' x) hg hx).2 ?_
  rw [formInChart_add, formInChart_add, Pi.add_apply, formInChart_mextDeriv hg _ hy,
    formInChart_mextDeriv hg _ hy, extDeriv_add h h']

/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem mextDeriv_const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) : mextDeriv I (fun x => c • ω x) x = c • mextDeriv I ω x := by
  have hx := mem_interiorChartAt_source (I := I) x
  have hg := isSmoothChart_interiorChartAt (I := I) x
  have hy := (interiorChartAt I x).map_source hx
  refine (mextDeriv_eq_iff (η := fun x => c • mextDeriv I ω x) hg hx).2 ?_
  rw [formInChart_smul (χ := fun _ => c), formInChart_mextDeriv hg _ hy]
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (c • formInChart I (interiorChartAt I x) ω) _) = _
  rw [fderiv_const_smul_field]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_smul _ _

/-- **Product rule** `d(χ ω) = dχ ∧ ω + χ dω`. -/
theorem mextDeriv_smul {χ : M → ℝ} (hχ : MDifferentiableAt I 𝓘(ℝ, ℝ) χ x)
    (hω : MDifferentiableFormAt I ω x) :
    mextDeriv I (fun x => χ x • ω x) x =
      oneWedge (mvfderiv I χ x) (ω x) + χ x • mextDeriv I ω x := by
  have hx := mem_interiorChartAt_source (I := I) x
  have hg := isSmoothChart_interiorChartAt (I := I) x
  have hy := (interiorChartAt I x).map_source hx
  refine (mextDeriv_eq_iff
    (η := fun x => oneWedge (mvfderiv I χ x) (ω x) + χ x • mextDeriv I ω x) hg hx).2 ?_
  set g := interiorChartAt I x
  have hd : DifferentiableAt ℝ (χ ∘ g.symm) (g x) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact MDifferentiableAt.comp (g x) (by rwa [g.left_inv hx]) (hg.mdifferentiableAt_symm hy)
  refine (extDeriv_smul_of_differentiableAt hd hω).trans ?_
  rw [formInChart_add, Pi.add_apply, formInChart_oneWedge, formInChart_smul,
    formInChart_mextDeriv hg _ hy, fderiv_comp_chart_symm hg χ hy]
  rfl

/-- The exterior derivative of a form of class `C^(k+1)` is of class `C^k`. -/
theorem ContMDiffFormOn.mextDeriv (h : ContMDiffFormOn I l ω U) (hU : IsOpen U) (hk : k + 1 ≤ l) :
    ContMDiffFormOn I k (_root_.mextDeriv I ω) U := by
  intro e he
  let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F (n := n)
  have h1 : ContDiffOn ℝ k (A ∘ fderiv ℝ (formInChart I e ω)) (chartSet e U) :=
    A.contDiff.comp_contDiffOn ((h e he).fderiv_of_isOpen (isOpen_chartSet e hU) hk)
  exact h1.congr fun _ hy => formInChart_mextDeriv he ω hy.1

/-- **`d d = 0`**. -/
theorem mextDeriv_mextDeriv (h : ContMDiffFormOn I k ω U) (hU : IsOpen U) (hk : 2 ≤ k)
    (hx : x ∈ U) : mextDeriv I (mextDeriv I ω) x = 0 := by
  have hx' := mem_interiorChartAt_source (I := I) x
  have hg := isSmoothChart_interiorChartAt (I := I) x
  refine (mextDeriv_eq_iff (η := fun _ => 0) hg hx').2 ?_
  set g := interiorChartAt I x
  have h1 : formInChart I g (mextDeriv I ω) =ᶠ[𝓝 (g x)] extDeriv (formInChart I g ω) := by
    filter_upwards [g.open_target.mem_nhds (g.map_source hx')] with y hy
      using formInChart_mextDeriv hg ω hy
  rw [h1.extDeriv_eq, formInChart_zero]
  exact extDeriv_extDeriv_apply (h.contDiffAt hU hg hx' hx) (by simpa using hk)

/-- **For a form of class `C^1` the weak exterior derivative is `mextDeriv`.** -/
theorem MHasWeakExtDeriv.of_contMDiffFormOn [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace F] (hU : IsOpen U) (hω : ContMDiffFormOn I 1 ω U) :
    MHasWeakExtDeriv I U ω (mextDeriv I ω) :=
  ⟨hU, fun e he => (HasWeakExtDeriv.of_contDiffOn (isOpen_chartSet e hU) (hω e he)).congr
    (fun _ _ => rfl) fun _ hy => (formInChart_mextDeriv he ω hy.1).symm⟩

/-! ### Pullback -/

section pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {g : OpenPartialHomeomorph N E'} {f : M → N} {V : Set N}
  {ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}

omit [BoundarylessManifold I M] in
private theorem formInChart_mpullbackForm_eventuallyEq [IsManifold J ∞ N]
    (he : IsSmoothChart I e) (hg : IsSmoothChart J g) (hf : ContMDiffAt I J 1 f x)
    (ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F) (hx : x ∈ e.source)
    (hfx : f x ∈ g.source) :
    formInChart I e (mpullbackForm I J f ω) =ᶠ[𝓝 (e x)]
      formPullback (g ∘ f ∘ e.symm) (formInChart J g ω) := by
  have := IsManifold.of_le (I := I) (M := M) (m := 1) (n := ∞) (by simp)
  have := IsManifold.of_le (I := J) (M := N) (m := 1) (n := ∞) (by simp)
  have h1 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  have h2 : ∀ᶠ z in 𝓝 x, ContMDiffAt I J 1 f z := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  filter_upwards [e.open_target.mem_nhds (e.map_source hx), h1.eventually h2,
    h1.eventually (hf.continuousAt.preimage_mem_nhds (g.open_source.mem_nhds hfx))]
    with y hy hd hfy
  exact formInChart_mpullbackForm he hg ω hy (hd.mdifferentiableAt one_ne_zero) hfy

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem contDiffAt_expression {l : WithTop ℕ∞} (he : IsSmoothChart I e)
    (hg : IsSmoothChart J g) (hf : ContMDiffAt I J l f x) (hl : l ≤ ∞) (hx : x ∈ e.source)
    (hfx : f x ∈ g.source) : ContDiffAt ℝ l (g ∘ f ∘ e.symm) (e x) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) I l e.symm (e x) :=
    (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).of_le hl
  have h2 : ContMDiffAt 𝓘(ℝ, E) J l (f ∘ e.symm) (e x) :=
    ContMDiffAt.comp (e x) (by rwa [e.left_inv hx]) h1
  have hpt : (f ∘ e.symm) (e x) = f x := by simp [e.left_inv hx]
  have h3 : ContMDiffAt J 𝓘(ℝ, E') l g ((f ∘ e.symm) (e x)) := by
    rw [hpt]
    exact (hg.contMDiffOn.contMDiffAt (g.open_source.mem_nhds hfx)).of_le hl
  exact contMDiffAt_iff_contDiffAt.1 (h3.comp (e x) h2)

variable [IsManifold J ∞ N] [BoundarylessManifold J N]

theorem MDifferentiableFormAt.mpullbackForm (hω : MDifferentiableFormAt J ω (f x))
    (hf : ContMDiffAt I J 2 f x) : MDifferentiableFormAt I (mpullbackForm I J f ω) x := by
  have hx := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hfx := mem_interiorChartAt_source (I := J) (f x)
  have hg := isSmoothChart_interiorChartAt (I := J) (f x)
  refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.formPullback ?_
    (contDiffAt_expression he hg hf (by simp) hx hfx))
    (formInChart_mpullbackForm_eventuallyEq he hg (hf.of_le (by simp)) ω hx hfx)
  have hpt : (interiorChartAt J (f x) ∘ f ∘ (interiorChartAt I x).symm) (interiorChartAt I x x) =
      interiorChartAt J (f x) (f x) := by simp [(interiorChartAt I x).left_inv hx]
  rw [hpt]
  exact hω

/-- **`d(f^* ω) = f^* dω`**, at every point where `f` is of class `C^2` and `ω` is
differentiable. -/
theorem mextDeriv_mpullbackForm (hω : MDifferentiableFormAt J ω (f x))
    (hf : ContMDiffAt I J 2 f x) :
    mextDeriv I (mpullbackForm I J f ω) x = mpullbackForm I J f (mextDeriv J ω) x := by
  have hx := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hfx := mem_interiorChartAt_source (I := J) (f x)
  have hg := isSmoothChart_interiorChartAt (I := J) (f x)
  rw [mextDeriv_eq_iff he hx]
  set e := interiorChartAt I x
  set g := interiorChartAt J (f x)
  have hpt : (g ∘ f ∘ e.symm) (e x) = g (f x) := by simp [e.left_inv hx]
  rw [(formInChart_mpullbackForm_eventuallyEq he hg (hf.of_le (by simp)) ω hx hfx).extDeriv_eq,
    (formInChart_mpullbackForm_eventuallyEq he hg (hf.of_le (by simp)) _ hx hfx).eq_of_nhds,
    extDeriv_formPullback (by rw [hpt]; exact hω)
      (contDiffAt_expression he hg hf (by simp) hx hfx), formPullback, formPullback, hpt,
    formInChart_mextDeriv hg ω (g.map_source hfx)]

/-- The pullback of a form of class `C^k` under a map of class `C^(k+1)` is of class `C^k`. -/
theorem ContMDiffFormOn.mpullbackForm (h : ContMDiffFormOn J k ω V) (hV : IsOpen V)
    (hU : IsOpen U) (hf : ContMDiffOn I J l f U) (hkl : k + 1 ≤ l) (hl : l ≤ ∞)
    (hmaps : MapsTo f U V) : ContMDiffFormOn I k (mpullbackForm I J f ω) U := by
  have hk : k ≤ l := le_self_add.trans hkl
  refine of_charts (hk.trans hl) fun x hx => ⟨_, isSmoothChart_interiorChartAt x,
    mem_interiorChartAt_source x, ?_⟩
  have hx' := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hfx := mem_interiorChartAt_source (I := J) (f x)
  have hg := isSmoothChart_interiorChartAt (I := J) (f x)
  have hfa := hf.contMDiffAt (hU.mem_nhds hx)
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.formPullback ?_
    (contDiffAt_expression he hg hfa hl hx' hfx) hkl)
    (formInChart_mpullbackForm_eventuallyEq he hg (hfa.of_le (le_add_self.trans hkl)) ω hx' hfx)
  simpa [(interiorChartAt I x).left_inv hx'] using h.contDiffAt hV hg hfx (hmaps hx)

end pullback

/-! ### Test forms -/

theorem formSupport_mextDeriv_subset (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formSupport (mextDeriv I ω) ⊆ formSupport ω := by
  refine (formSupport_subset_iff (isClosed_formSupport ω)).2 fun x hx => ?_
  rw [mextDeriv_congr (ω' := fun _ => 0) (notMem_formSupport_iff.1 hx), mextDeriv_zero]

variable (I) in
/-- A test form on `U`: a smooth form on `M` with compact support inside `U`. -/
structure IsTestForm (U : Set M) (α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) : Prop where
  contMDiffFormOn : ContMDiffFormOn I ∞ α univ
  hasCompactFormSupport : HasCompactFormSupport α
  formSupport_subset : formSupport α ⊆ U

namespace IsTestForm

variable {α β : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

section

omit [IsManifold I ∞ M] [BoundarylessManifold I M]

theorem mono (h : IsTestForm I U α) (hUV : U ⊆ V) : IsTestForm I V α :=
  ⟨h.contMDiffFormOn, h.hasCompactFormSupport, h.formSupport_subset.trans hUV⟩

/-- A smooth form with support inside the support of a test form is a test form. -/
theorem of_formSupport_subset (h : IsTestForm I U α) {m : ℕ}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F} (hη : ContMDiffFormOn I ∞ η univ)
    (hs : formSupport η ⊆ formSupport α) : IsTestForm I U η :=
  ⟨hη, h.hasCompactFormSupport.of_subset hs, hs.trans h.formSupport_subset⟩

theorem zero : IsTestForm I U fun x => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F) := by
  have h : formSupport (fun x : M => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F)) = ∅ := by
    simp [formSupport]
  refine ⟨ContMDiffFormOn.zero, ?_, ?_⟩
  · rw [HasCompactFormSupport, h]
    exact isCompact_empty
  · rw [h]
    exact empty_subset _

theorem add (h : IsTestForm I U α) (h' : IsTestForm I U β) :
    IsTestForm I U fun x => α x + β x where
  contMDiffFormOn := h.contMDiffFormOn.add h'.contMDiffFormOn
  hasCompactFormSupport :=
    (h.hasCompactFormSupport.union h'.hasCompactFormSupport).of_isClosed_subset
      (isClosed_formSupport _) (formSupport_add_subset α β)
  formSupport_subset :=
    (formSupport_add_subset α β).trans (union_subset h.formSupport_subset h'.formSupport_subset)

theorem neg (h : IsTestForm I U α) : IsTestForm I U fun x => -α x :=
  h.of_formSupport_subset h.contMDiffFormOn.neg (formSupport_neg α).subset

theorem sub (h : IsTestForm I U α) (h' : IsTestForm I U β) :
    IsTestForm I U fun x => α x - β x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (h : IsTestForm I U α) : IsTestForm I U fun x => c • α x :=
  h.of_formSupport_subset (h.contMDiffFormOn.const_smul c)
    (formSupport_smul_subset (fun _ => c) α)

/-- The product with a smooth function. -/
theorem smul (h : IsTestForm I U α) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) :
    IsTestForm I U fun x => χ x • α x :=
  h.of_formSupport_subset (h.contMDiffFormOn.smul hχ.contMDiffOn le_rfl)
    (formSupport_smul_subset χ α)

end

/-- The exterior derivative of a test form is a test form. -/
theorem mextDeriv (h : IsTestForm I U α) : IsTestForm I U (mextDeriv I α) :=
  h.of_formSupport_subset (h.contMDiffFormOn.mextDeriv isOpen_univ (by simp))
    (formSupport_mextDeriv_subset α)

end IsTestForm

/-- **Test forms from charts.** A smooth form on `E` with compact support in the chart gives a test
form on `M`. -/
theorem isTestForm_ofChart [T2Space M] (he : IsSmoothChart I e) {α : E → E [⋀^Fin n]→L[ℝ] F}
    (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ chartSet e U) :
    IsTestForm I U (ofChart I e α) := by
  have hst : tsupport α ⊆ e.target := hs.trans (chartSet_subset_target e U)
  have hK : IsCompact (e.symm '' tsupport α) :=
    hc.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hst)
  have h0 : ∀ x ∉ e.symm '' tsupport α, ofChart I e α x = 0 := by
    intro x hx
    by_cases hxe : x ∈ e.source
    · have h1 : e x ∉ tsupport α := fun h => hx ⟨e x, h, e.left_inv hxe⟩
      rw [ofChart_of_mem he α hxe, image_eq_zero_of_notMem_tsupport h1]
      rfl
    · exact ofChart_of_notMem α hxe
  have hsub : formSupport (ofChart I e α) ⊆ e.symm '' tsupport α :=
    (formSupport_subset_iff hK.isClosed).2 h0
  refine ⟨?_, hK.of_isClosed_subset (isClosed_formSupport _) hsub, hsub.trans ?_⟩
  · refine ContMDiffFormOn.of_charts le_rfl fun x _ => ?_
    by_cases hxe : x ∈ e.source
    · refine ⟨e, he, hxe, hα.contDiffAt.congr_of_eventuallyEq ?_⟩
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with y hy
        using formInChart_ofChart he α hy
    · have hx := mem_interiorChartAt_source (I := I) x
      refine ⟨_, isSmoothChart_interiorChartAt x, hx, ?_⟩
      set g := interiorChartAt I x
      have h1 : Tendsto g.symm (𝓝 (g x)) (𝓝 x) := by
        simpa [g.left_inv hx] using (g.continuousAt_symm (g.map_source hx)).tendsto
      have h2 : ∀ᶠ z in 𝓝 x, ofChart I e α z = 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h =>
          hxe ((image_subset_iff.2 fun y hy => e.map_target (hst hy)) h)] with z hz using h0 z hz
      refine (contDiffAt_const (c := (0 : E [⋀^Fin n]→L[ℝ] F))).congr_of_eventuallyEq ?_
      filter_upwards [h1.eventually h2] with y hy
      rw [formInChart, hy]
      rfl
  · rintro _ ⟨y, hy, rfl⟩
    exact (hs hy).2

/-- **The exterior derivative of a form that is given in a chart.** -/
theorem mextDeriv_ofChart [T2Space M] (he : IsSmoothChart I e) {α : E → E [⋀^Fin n]→L[ℝ] F}
    (hα : HasCompactSupport α) (hs : tsupport α ⊆ e.target) (x : M) :
    mextDeriv I (ofChart I e α) x = ofChart I e (extDeriv α) x := by
  by_cases hx : x ∈ e.source
  · have hy := e.map_source hx
    rw [mextDeriv_eq_iff (η := ofChart I e (extDeriv α)) he hx, formInChart_ofChart he _ hy]
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [e.open_target.mem_nhds hy] with y hy using formInChart_ofChart he α hy
  · rw [ofChart_of_notMem _ hx]
    refine eq_zero_of_notMem_formSupport fun h => hx ?_
    exact (formSupport_ofChart_subset he hα.isCompact hs subset_rfl
      (formSupport_mextDeriv_subset _ h)).1

/-- **There are many test forms**: every alternating map on a tangent space is the value of a test
form with support in a given neighbourhood of the point. -/
theorem exists_isTestForm_eq [FiniteDimensional ℝ E] [T2Space M] (hU : IsOpen U) (hx : x ∈ U)
    (a : TangentSpace I x [⋀^Fin n]→L[ℝ] F) : ∃ α, IsTestForm I U α ∧ α x = a := by
  have hx' := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  set e := interiorChartAt I x
  have hO : chartSet e U ∈ 𝓝 (e x) := (isOpen_chartSet e hU).mem_nhds (mem_chartSet_of_mem hx' hx)
  obtain ⟨φ, hφ, hφc, hφs, -, hφ1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hO
  let c : E [⋀^Fin n]→L[ℝ] F :=
    a.compContinuousLinearMap ((he.mfderivEquiv hx').symm : E →L[ℝ] TangentSpace I x)
  refine ⟨ofChart I e fun y => φ y • c, isTestForm_ofChart he (hφs.smul contDiff_const)
    hφc.smul_right ((tsupport_smul_subset_left φ _).trans hφ), ?_⟩
  rw [ofChart_of_mem he _ hx', hφ1, one_smul]
  ext v
  simp [c, Function.comp_def]

end manifold
