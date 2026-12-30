/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.HolomorphicBundle
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The holomorphic vector bundles of Mathlib, and the cotangent bundle

* `HolomorphicBundle.ofVectorBundle`: a vector bundle over a Riemann surface in the sense of Mathlib
  (`FiberBundle F E`, `VectorBundle ℂ F E`), whose changes of trivializations are continuously
  differentiable over `ℂ`, is a holomorphic vector bundle in the sense of this library.
* `HolomorphicBundle.mem_sections_ofVectorBundle`: **the holomorphic sections are the same**: `f` is
  holomorphic if and only if `x ↦ ⟨x, f x⟩` is differentiable over `ℂ` as a map to the total space.
* `RiemannSurface.isManifold_omega`: the charts of a Riemann surface are analytic. So the tangent
  bundle is a holomorphic vector bundle of Mathlib.
* `RiemannSurface.tangentLine`, `RiemannSurface.cotangentLine`, `RiemannSurface.quadraticLine`:
  **the tangent bundle `T`, the cotangent bundle `K` and `K² = Hom(T, K)`**. The frame at `p` is
  `∂/∂z`, or `dz`, for the coordinate `z` of the chart at `p`.
* `RiemannSurface.formInChart_toOneForm`, `RiemannSurface.toOneForm_eq_smul_mpullbackForm`: in the
  domain of the chart at `p` a section of `K` is `g dz`, where `g` is its coordinate.
* `RiemannSurface.mem_sections_cotangentLine`: the holomorphic sections of `K` are the holomorphic
  1-forms.
* `RiemannSurface.mextDeriv_toOneForm`: `du = ∂̄u` for a smooth section `u` of `K`.
-/

open Set Filter Module Bundle
open scoped Manifold Topology RiemannSurface

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-! ### The bundles of Mathlib -/

namespace HolomorphicBundle

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F] (b : Basis ι ℂ F) (E : M → Type*) [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle 1 F E 𝓘(ℂ, ℂ)]

omit [Fintype ι] [DecidableEq ι] in
/-- A coordinate of a differentiable map to a space of finite dimension. -/
private theorem mdifferentiableAt_repr {g : M → F} {x : M} [FiniteDimensional ℂ F]
    (hg : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F) g x) (i : ι) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => b.repr (g z) i) x :=
  ((b.coord i).toContinuousLinearMap.differentiableAt.mdifferentiableAt (x := g x)).comp x hg

/-- **A holomorphic vector bundle in the sense of Mathlib** is one in the sense of this library. -/
noncomputable def ofVectorBundle : HolomorphicBundle ι E where
  frame x :=
    { baseSet := (trivializationAt F E x).baseSet
      isOpen_baseSet := (trivializationAt F E x).open_baseSet
      vec i y := (trivializationAt F E x).symmL ℂ y (b i)
      coeff y := b.equivFun.toLinearMap ∘ₗ
        ((trivializationAt F E x).continuousLinearMapAt ℂ y : E y →ₗ[ℂ] F)
      coeff_vec y hy i := by
        change b.equivFun ((trivializationAt F E x).continuousLinearMapAt ℂ y
          ((trivializationAt F E x).symmL ℂ y (b i))) = _
        rw [(trivializationAt F E x).continuousLinearMapAt_symmL (R := ℂ) hy]
        ext j
        rw [b.equivFun_self, Pi.single_apply]
        exact if_congr eq_comm rfl rfl
      sum_coeff y hy v := by
        have h1 := b.sum_repr ((trivializationAt F E x).continuousLinearMapAt ℂ y v)
        have h2 := congrArg ((trivializationAt F E x).symmL ℂ y) h1
        rw [map_sum, (trivializationAt F E x).symmL_continuousLinearMapAt (R := ℂ) hy] at h2
        simpa using h2 }
  mem_baseSet x := mem_baseSet_trivializationAt F E x
  holomorphic x y i j := by
    have : FiniteDimensional ℂ F := .of_basis b
    intro z hz
    have h1 := (contMDiffOn_coordChangeL (n := 1) (IB := 𝓘(ℂ, ℂ)) (trivializationAt F E y)
      (trivializationAt F E x)).contMDiffAt (((trivializationAt F E y).open_baseSet.inter
        (trivializationAt F E x).open_baseSet).mem_nhds ⟨hz.2, hz.1⟩)
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F) (fun w => ((trivializationAt F E y).coordChangeL ℂ
        (trivializationAt F E x) w : F →L[ℂ] F) (b j)) z :=
      (h1.mdifferentiableAt one_ne_zero).clm_apply mdifferentiableAt_const
    refine ((mdifferentiableAt_repr b h2 i).congr_of_eventuallyEq
      (eventually_of_mem (((trivializationAt F E y).open_baseSet.inter
        (trivializationAt F E x).open_baseSet).mem_nhds ⟨hz.2, hz.1⟩)
          fun w hw => ?_)).mdifferentiableWithinAt
    change b.equivFun ((trivializationAt F E x).continuousLinearMapAt ℂ w
      ((trivializationAt F E y).symmL ℂ w (b j))) i = _
    refine congrArg (fun v => b.equivFun v i) ?_
    refine Eq.trans ?_ ((trivializationAt F E y).coordChangeL_apply (R := ℂ)
      (trivializationAt F E x) hw (b j)).symm
    rw [(trivializationAt F E x).continuousLinearMapAt_apply_of_mem ℂ hw.2,
      (trivializationAt F E y).symmL_apply (R := ℂ) hw.1]

variable {E}

/-- **The holomorphic sections are those of Mathlib.** -/
theorem mem_sections_ofVectorBundle {f : ∀ x, E x} : f ∈ (ofVectorBundle b E).sections ↔
    MDifferentiable 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) fun x => TotalSpace.mk' F x (f x) := by
  have : FiniteDimensional ℂ F := .of_basis b
  refine mem_sections_iff_coord.trans (forall_congr' fun x => ?_)
  rw [mdifferentiableAt_section_iff]
  have h1 : ∀ i, (ofVectorBundle b E).coord x f i =ᶠ[𝓝 x]
      fun z => b.repr (trivializationAt F E x ⟨z, f z⟩).2 i := fun i =>
    eventually_of_mem ((trivializationAt F E x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E x)) fun z hz => by
        change b.equivFun ((trivializationAt F E x).continuousLinearMapAt ℂ z (f z)) i = _
        rw [(trivializationAt F E x).continuousLinearMapAt_apply_of_mem ℂ hz]
        rfl
  constructor
  · intro h
    have h2 : (fun z => (trivializationAt F E x ⟨z, f z⟩).2) = fun z =>
        (b.equivFun.symm : (ι → ℂ) →ₗ[ℂ] F).toContinuousLinearMap
          fun i => b.repr (trivializationAt F E x ⟨z, f z⟩).2 i :=
      funext fun z => (b.equivFun.symm_apply_apply _).symm
    rw [h2]
    exact (ContinuousLinearMap.differentiableAt _).mdifferentiableAt.comp x
      (mdifferentiableAt_pi_space.2 fun i => (h i).congr_of_eventuallyEq (h1 i).symm)
  · exact fun h i => (mdifferentiableAt_repr b h i).congr_of_eventuallyEq (h1 i)

end HolomorphicBundle

/-! ### The tangent bundle -/

/-- A holomorphic change of coordinates is analytic. -/
theorem contDiffGroupoid_le_omega :
    contDiffGroupoid 1 𝓘(ℂ, ℂ) ≤ contDiffGroupoid (⊤ : WithTop ℕ∞) 𝓘(ℂ, ℂ) := by
  have key {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
      (hf : ContDiffOn ℂ 1 (𝓘(ℂ, ℂ) ∘ f ∘ 𝓘(ℂ, ℂ).symm) (𝓘(ℂ, ℂ).symm ⁻¹' s ∩ range 𝓘(ℂ, ℂ))) :
      ContDiffOn ℂ (⊤ : WithTop ℕ∞) (𝓘(ℂ, ℂ) ∘ f ∘ 𝓘(ℂ, ℂ).symm)
        (𝓘(ℂ, ℂ).symm ⁻¹' s ∩ range 𝓘(ℂ, ℂ)) := by
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ] at hf ⊢
    exact (hf.differentiableOn one_ne_zero).contDiffOn hs
  refine StructureGroupoid.le_iff.2 fun e he => ?_
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he ⊢
  exact ⟨key e.open_source he.1, key e.open_target he.2⟩

variable (M) in
/-- **A Riemann surface is an analytic manifold.** -/
theorem isManifold_omega [IsManifold 𝓘(ℂ, ℂ) 1 M] :
    IsManifold 𝓘(ℂ, ℂ) (⊤ : WithTop ℕ∞) M where
  compatible he he' := contDiffGroupoid_le_omega (StructureGroupoid.compatible _ he he')

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

variable (M) in
/-- **The tangent bundle `T`**, with the structure of Mathlib. The frame at `p` is `∂/∂z` for the
coordinate `z` of the chart at `p`, see `tangentLine_vec`. -/
noncomputable def tangentLine : HolomorphicBundle (Fin 1) fun x : M => TangentSpace 𝓘(ℂ, ℂ) x :=
  haveI := isManifold_omega M
  .ofVectorBundle (F := ℂ) (Basis.singleton (Fin 1) ℂ) _

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- The derivative of the inverse of a holomorphic chart is the multiplication with a number. -/
theorem chartDerivSymm_eq_mul {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) {y : ℂ} (hy : y ∈ e.target) :
    ∃ c : ℂ, (∀ v : ℂ, chartDerivSymm 𝓘(ℝ, ℂ) e y v = (v * c : ℂ)) ∧
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm y (1 : ℂ) = c := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds hy)).mdifferentiableAt one_ne_zero
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm y
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm y (L.restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
    HasMFDerivAt.restrictScalars_real h1.hasMFDerivAt
  refine ⟨L 1, fun v => ?_, rfl⟩
  have h3 : chartDerivSymm 𝓘(ℝ, ℂ) e y v = L v :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => A v) h2.mfderiv
  have h4 : L v = v * L 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact h3.trans h4

theorem tangentLine_baseSet (p : M) :
    ((tangentLine M).frame p).baseSet = (chartAt ℂ p).source :=
  haveI := isManifold_omega M
  TangentBundle.trivializationAt_baseSet p

/-- **The frame of the tangent bundle at `p` is `∂/∂z`** for the coordinate `z` of the chart at
`p`. -/
theorem tangentLine_vec (p : M) {y : ℂ} (hy : y ∈ (chartAt ℂ p).target) (i : Fin 1) (v : ℂ) :
    chartDerivSymm 𝓘(ℝ, ℂ) (chartAt ℂ p) y v =
      v • ((tangentLine M).frame p).vec i ((chartAt ℂ p).symm y) := by
  have := isManifold_omega M
  obtain ⟨c, hc, h1⟩ := chartDerivSymm_eq_mul (IsManifold.chart_mem_maximalAtlas p) hy
  refine (hc v).trans (congrArg (v * ·) ?_)
  have hx := (chartAt ℂ p).map_target hy
  have h2 := TangentBundle.symmL_trivializationAt (I := 𝓘(ℂ, ℂ)) hx
  have h3 : ((tangentLine M).frame p).vec i ((chartAt ℂ p).symm y) =
      (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) p).symmL ℂ ((chartAt ℂ p).symm y) (1 : ℂ) := by
    change (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) p).symmL ℂ ((chartAt ℂ p).symm y)
      (Basis.singleton (Fin 1) ℂ i) = _
    rw [Basis.singleton_apply]
  rw [← h1]
  refine Eq.trans ?_ (h3.trans (congrArg (fun A : ℂ →L[ℂ] ℂ => A 1) h2)).symm
  simp only [extChartAt, mfld_simps, mfderivWithin_univ]
  exact congrArg (fun w => (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p).symm w : ℂ →L[ℂ] ℂ) (1 : ℂ))
    ((chartAt ℂ p).right_inv hy).symm

/-! ### The cotangent bundle -/

variable (M) in
/-- **The cotangent bundle `K`**, that is `Hom(T, ℂ)`. The frame at `p` is `dz`. -/
noncomputable def cotangentLine :
    HolomorphicBundle (Fin 1) fun x : M => TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ :=
  ((tangentLine M).hom (trivialLine M)).reindex (Equiv.uniqueProd (Fin 1) (Fin 1))

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- A complex linear functional on the tangent space at `x`, as a real 1-form. -/
noncomputable def toOneForm {x : M} (ℓ : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ :=
  (ℓ (tangentOne x) • dz : ℂ [⋀^Fin 1]→L[ℝ] ℂ)

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem toOneForm_apply {x : M} (ℓ : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) (v : Fin 1 → ℂ) :
    toOneForm ℓ v = ℓ (v 0 : ℂ) := by
  refine Eq.trans ?_ (congrArg ℓ (eq_smul_tangentOne x (v 0))).symm
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

theorem wedgeOne_smul_dzbar_smul_dz (a b : ℂ) : ContinuousAlternatingMap.wedgeOne (a • dzbar)
    (b • dz) = (a * b) • ContinuousAlternatingMap.wedgeOne dzbar dz := by
  ext v
  simp only [ContinuousAlternatingMap.wedgeOne_apply, _root_.smul_apply, dz_apply, dzbar_apply,
    smul_eq_mul, Matrix.cons_val_fin_one]
  ring

variable {u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ}

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem isOneZero_toOneForm (u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) :
    IsOneZero fun x => toOneForm (u x) := fun x v => by
  refine (toOneForm_apply (u x) _).trans (Eq.trans ?_
    (congrArg (Complex.I * ·) (toOneForm_apply (u x) ![(v : ℂ)])).symm)
  exact (u x).map_smul Complex.I v

/-- The coordinate of `u` in the frame at `p` is the value of `u` on `∂/∂z`. -/
theorem coord_cotangentLine (p : M) (u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) (i : Fin 1)
    (x : M) : (cotangentLine M).coord p u i x = u x (((tangentLine M).frame p).vec 0 x) := by
  rw [Subsingleton.elim i 0]
  rfl

theorem cotangentLine_baseSet (p : M) :
    ((cotangentLine M).frame p).baseSet = (chartAt ℂ p).source :=
  (inter_univ _).trans (tangentLine_baseSet p)

/-- **In the chart at `p` a section of `K` is `g dz`**, where `g` is its coordinate. -/
theorem formInChart_toOneForm (p : M) (u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) {y : ℂ}
    (hy : y ∈ (chartAt ℂ p).target) :
    formInChart 𝓘(ℝ, ℂ) (chartAt ℂ p) (fun x => toOneForm (u x)) y =
      (cotangentLine M).coord p u 0 ((chartAt ℂ p).symm y) • dz := by
  ext v
  rw [formInChart_apply, coord_cotangentLine]
  refine (toOneForm_apply (u _) _).trans ((congrArg (u _) (tangentLine_vec p hy 0 (v 0))).trans ?_)
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- In the domain of the chart at `p` a section `u` of `K` is `g dz`, where `g` is its
coordinate. -/
theorem toOneForm_eq_smul_mpullbackForm (p : M) (u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ)
    {x : M} (hx : x ∈ (chartAt ℂ p).source) : toOneForm (u x) = (cotangentLine M).coord p u 0 x •
      mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) (fun _ => dz) x := by
  have hs := isSmoothChart_chartAt (M := M) p
  have hy := (chartAt ℂ p).map_source hx
  refine (formInChart_apply_chart_inj (ω := fun x => toOneForm (u x)) (ω' := fun x =>
    (cotangentLine M).coord p u 0 x • mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) (fun _ => dz) x)
      hs hx).1 ?_
  have h1 : formInChart 𝓘(ℝ, ℂ) (chartAt ℂ p) (mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p)
      fun _ => dz) (chartAt ℂ p x) = dz := by
    have h2 := formInChart_ofChart hs (fun _ => dz) hy
    rwa [formInChart, ofChart, ite_eq_left ((chartAt ℂ p).map_target hy)] at h2
  rw [formInChart_toOneForm p u hy]
  exact (congrArg ((cotangentLine M).coord p u 0 ((chartAt ℂ p).symm (chartAt ℂ p x)) • ·)
    h1).symm

/-- In the point `p` the coordinate of `u` is the value of `u` on the vector `1`. -/
theorem coord_cotangentLine_self (p : M) (u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) :
    (cotangentLine M).coord p u 0 p = u p (tangentOne p) := by
  have h1 := formInChart_toOneForm p u ((chartAt ℂ p).map_source (mem_chart_source ℂ p))
  have h2 := formInChart_interiorChartAt (I := 𝓘(ℝ, ℂ)) (fun x => toOneForm (u x)) p ![(1 : ℂ)]
  rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h1
  have h3 := (DFunLike.congr_fun h1 ![(1 : ℂ)]).symm.trans (h2.trans (toOneForm_apply (u p) _))
  exact (mul_one _).symm.trans h3

/-- **A section of `K` with a smooth coordinate is a smooth 1-form**, in a set on which the frame
at `p` is defined. -/
theorem contMDiffFormOn_toOneForm_of_coord {p : M} {U : Set M} (hU : U ⊆ (chartAt ℂ p).source)
    (h : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((cotangentLine M).coord p u 0) x) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (fun x => toOneForm (u x)) U := by
  refine .of_charts le_rfl fun x hx => ⟨chartAt ℂ p, isSmoothChart_chartAt p, hU hx, ?_⟩
  have ho := (chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (hU hx))
  have h1 : ContDiffAt ℝ ∞ ((cotangentLine M).coord p u 0 ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p x) :=
    (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (chartAt ℂ p x)
      (by rw [(chartAt ℂ p).left_inv (hU hx)]; exact h x hx)
        ((isSmoothChart_chartAt p).contMDiffOn_symm.contMDiffAt ho)).contDiffAt
  exact (h1.smul contDiffAt_const).congr_of_eventuallyEq
    (eventually_of_mem ho fun y hy => formInChart_toOneForm p u hy)

/-- **A smooth section of `K` is a smooth 1-form.** -/
theorem contMDiffFormOn_toOneForm (hu : (cotangentLine M).IsSmooth u) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (fun x => toOneForm (u x)) univ :=
  .of_locally le_rfl fun x _ => ⟨(chartAt ℂ x).source, (chartAt ℂ x).open_source,
    mem_chart_source ℂ x, contMDiffFormOn_toOneForm_of_coord (p := x) (by simp) fun _ hz =>
      hu.contMDiffAt (by simpa [cotangentLine_baseSet] using hz) 0⟩

/-- **`du = ∂̄u`** for a smooth section `u` of `K`, as 2-forms: `d(g dz) = (∂g/∂z̄) dz̄ ∧ dz`. -/
theorem mextDeriv_toOneForm (hu : (cotangentLine M).IsSmooth u) (x : M) :
    mextDeriv 𝓘(ℝ, ℂ) (fun x => toOneForm (u x)) x =
      ((cotangentLine M).dbar u x (tangentOne x) (tangentOne x) •
        ContinuousAlternatingMap.wedgeOne dzbar dz : ℂ [⋀^Fin 2]→L[ℝ] ℂ) := by
  have hx : x ∈ ((cotangentLine M).frame x).baseSet := (cotangentLine M).mem_baseSet x
  let c := (cotangentLine M).coord x u 0
  let θ : ∀ z : M, TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 1]→L[ℝ] ℂ :=
    fun z => toOneForm (((cotangentLine M).frame x).vec 0 z)
  have hs := isSmoothChart_chartAt x
  have hy := (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  have ho := (chartAt ℂ x).open_target.mem_nhds hy
  -- in the chart at `x` the form `θ` is `dz`
  have h1 : formInChart 𝓘(ℝ, ℂ) (chartAt ℂ x) θ =ᶠ[𝓝 (chartAt ℂ x x)] fun _ => dz :=
    eventually_of_mem ho fun y hy => by
      refine (formInChart_toOneForm x _ hy).trans ?_
      have h2 : (chartAt ℂ x).symm y ∈ ((cotangentLine M).frame x).baseSet := by
        rw [cotangentLine_baseSet]
        exact (chartAt ℂ x).map_target hy
      rw [HolomorphicBundle.coord, ((cotangentLine M).frame x).coeff_vec_apply h2, ite_eq_left rfl,
        one_smul]
  have h2 : MDifferentiableFormAt 𝓘(ℝ, ℂ) θ x :=
    (mdifferentiableFormAt_iff hs (mem_chart_source ℂ x)).2
      ((differentiableAt_const _).congr_of_eventuallyEq h1)
  have h3 : mextDeriv 𝓘(ℝ, ℂ) θ x = 0 := by
    rw [← formInChart_apply_chart_eq_zero hs (mem_chart_source ℂ x), formInChart_mextDeriv hs _ hy,
      h1.extDeriv_eq, extDeriv, fderiv_const_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℂ ℂ)
  have h4 : ∀ᶠ z in 𝓝 x, toOneForm (u z) = c z • θ z :=
    eventually_of_mem ((cotangentLine M).baseSet_mem_nhds hx) fun z hz => by
      have h5 := ((cotangentLine M).frame x).sum_coeff z hz (u z)
      rw [Fin.sum_univ_one] at h5
      ext v
      exact (toOneForm_apply (u z) v).trans ((congrArg (fun ℓ => ℓ (v 0)) h5.symm).trans
        (congrArg (c z * ·) (toOneForm_apply (((cotangentLine M).frame x).vec 0 z) v).symm))
  have hθ : IsOneZero θ := isOneZero_toOneForm fun z => ((cotangentLine M).frame x).vec 0 z
  rw [mextDeriv_congr h4, mextDeriv_smul_complex (hu.mdifferentiableAt hx 0) h2, h3, smul_zero,
    add_zero, wedge_mvfderiv hθ]
  have h6 : (cotangentLine M).dbar u x (tangentOne x) (tangentOne x) =
      dbar c x ![(1 : ℂ)] * θ x ![(1 : ℂ)] := by
    rw [HolomorphicBundle.dbar_apply_one, Fin.sum_univ_one]
    exact congrArg (dbar c x ![(1 : ℂ)] * ·)
      (toOneForm_apply (((cotangentLine M).frame x).vec 0 x) ![(1 : ℂ)]).symm
  have h7 := (isZeroOne_dbar c).eq_smul_dzbar x
  rw [h6]
  exact (congrArg₂ (ContinuousAlternatingMap.wedgeOne (V := ℂ)) h7 (hθ.eq_smul_dz x)).trans
    (wedgeOne_smul_dzbar_smul_dz _ _)

/-- **The holomorphic sections of `K` are the holomorphic 1-forms.** -/
theorem mem_sections_cotangentLine :
    u ∈ (cotangentLine M).sections ↔ IsHolomorphicOneForm fun x => toOneForm (u x) := by
  constructor
  · intro hu
    have h1 := HolomorphicBundle.isSmooth_of_mem_sections hu
    refine isHolomorphicOneForm_iff.2 ⟨contMDiffFormOn_toOneForm h1, isOneZero_toOneForm u,
      fun x => ?_⟩
    rw [mextDeriv_toOneForm h1, HolomorphicBundle.dbar_eq_zero hu]
    exact zero_smul _ _
  · intro hu
    refine HolomorphicBundle.mem_sections_iff_coord.2 fun x i => ?_
    obtain ⟨g, hg, h1⟩ := hu.exists_eq (IsManifold.chart_mem_maximalAtlas x)
    have hx := mem_chart_source ℂ x
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (g ∘ chartAt ℂ x) x :=
      (hg.differentiableAt ((chartAt ℂ x).open_target.mem_nhds
        ((chartAt ℂ x).map_source hx))).mdifferentiableAt.comp x
          (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hx)
    refine h2.congr_of_eventuallyEq
      (eventually_of_mem ((chartAt ℂ x).open_source.mem_nhds hx) fun z hz => ?_)
    have h3 := (formInChart_toOneForm x u ((chartAt ℂ x).map_source hz)).symm.trans
      (h1 _ ((chartAt ℂ x).map_source hz))
    rw [(chartAt ℂ x).left_inv hz] at h3
    simpa [Subsingleton.elim i 0] using DFunLike.congr_fun h3 ![1]

/-! ### The bundles `Hom(E, K)` and `K²` -/

/-- **The bundle `Hom(E, K)`**, the partner of `E` in Serre duality. -/
noncomputable def HolomorphicBundle.homCotangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] (𝓔 : HolomorphicBundle ι E) :
    HolomorphicBundle ι fun x => E x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ :=
  (𝓔.hom (cotangentLine M)).reindex (Equiv.uniqueProd ι (Fin 1))

variable (M) in
/-- **The bundle `K²`**, as `Hom(T, K)`. Its holomorphic sections are the holomorphic quadratic
differentials. -/
noncomputable def quadraticLine : HolomorphicBundle (Fin 1) fun x : M =>
    TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ :=
  (tangentLine M).homCotangent

end RiemannSurface
