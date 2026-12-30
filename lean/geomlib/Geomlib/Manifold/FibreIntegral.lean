/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.FibreIntegral
import Geomlib.Manifold.ExtDeriv

/-!
# Integration of forms on `ℝ × M` over the interval `[0, 1]`

`mfibreIntegral I β` is the form of degree `n` on `M` whose value at `x` is the integral over
`t ∈ [0, 1]` of `ι_{∂/∂t} β`, restricted to the slice `{t} × M`, where `β` is a form of degree
`n + 1` on `ℝ × M`. The tangent space of `ℝ × M` at `(t, x)` is `ℝ × T_x M`, so for fixed `x` all
values of the integrand are alternating maps on the same space `T_x M`.

* `formInChart_mfibreIntegral`: in charts this is `fibreIntegral`. No regularity of `β` is needed.
* `ContMDiffFormOn.mfibreIntegral`: the integral of a form of class `C^k` is of class `C^k`.
* `mextDeriv_mfibreIntegral_add`: **the homotopy formula** `d (∫ β) + ∫ dβ = i₁^* β - i₀^* β` for
  the slices `i_t x = (t, x)`; `mfibreIntegral_mextDeriv_zero` is the formula in degree 0.
-/

open Set Filter MeasureTheory
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- **Integration over the interval `[0, 1]`** of a form of degree `n + 1` on `ℝ × M`. The result is
a form of degree `n` on `M`. -/
noncomputable def mfibreIntegral
    (β : ∀ p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p [⋀^Fin (n + 1)]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  (∫ t in Icc (0 : ℝ) 1, fibreCLM E F n (β (t, x)) : E [⋀^Fin n]→L[ℝ] F)

/-- A chart of `M` gives a chart of `ℝ × M`. -/
local notation "ℝ×' " e:max => OpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℝ) e

variable {e : OpenPartialHomeomorph M E}

theorem chartDerivSymm_refl_prod (he : IsSmoothChart I e) (t : ℝ) {y : E} (hy : y ∈ e.target)
    (v : ℝ × E) : (chartDerivSymm (𝓘(ℝ, ℝ).prod I) (ℝ×' e) (t, y) v : ℝ × E) =
      (v.1, chartDerivSymm I e y v.2) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × E → ℝ) (t, y) :=
    differentiableAt_fst.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) (Prod.snd : ℝ × E → E) (t, y) :=
    differentiableAt_snd.mdifferentiableAt
  have h3 := he.mdifferentiableAt_symm hy
  have h4 := h1.mfderiv_prod (h3.comp (t, y) h2)
  rw [mfderiv_comp (t, y) h3 h2, mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_fst, fderiv_snd] at h4
  exact congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L v) h4

/-- The contraction with `∂/∂t` and restriction to the slice `{t} × M`, in charts. -/
theorem formInChart_fibreCLM (he : IsSmoothChart I e)
    (β : ∀ p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p [⋀^Fin (n + 1)]→L[ℝ] F) (t : ℝ) {y : E}
    (hy : y ∈ e.target) : formInChart I e (fun x => fibreCLM E F n (β (t, x))) y =
      fibreCLM E F n (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) β (t, y)) := by
  ext v
  rw [fibreCLM_apply, formInChart_apply]
  refine congrArg (β (t, e.symm y)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · have h2 : ((1 : ℝ), (chartDerivSymm I e y (0 : E) : E)) = (1, 0) :=
      congrArg (Prod.mk 1) (map_zero (chartDerivSymm I e y))
    exact ((chartDerivSymm_refl_prod he t hy (1, 0)).trans h2).symm
  · exact (chartDerivSymm_refl_prod he t hy (0, v i)).symm

/-- **The integral in charts.** -/
theorem formInChart_mfibreIntegral (he : IsSmoothChart I e)
    (β : ∀ p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p [⋀^Fin (n + 1)]→L[ℝ] F) {y : E}
    (hy : y ∈ e.target) : formInChart I e (mfibreIntegral I β) y =
      fibreIntegral (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) β) y := by
  let L : E ≃L[ℝ] E := he.mdifferentiable.symm.mfderiv hy
  have h1 := L.symm.continuousAlternatingMapCongrLeft (F := F) (ι := Fin n)
    |>.integral_comp_comm (μ := volume.restrict (Icc (0 : ℝ) 1))
      fun t => fibreCLM E F n (β (t, e.symm y))
  exact h1.symm.trans (integral_congr_ae (.of_forall fun t => formInChart_fibreCLM he β t hy))

variable {β : ∀ p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p [⋀^Fin (n + 1)]→L[ℝ] F}
  {U : Set M} {W : Set (ℝ × M)} {k : WithTop ℕ∞}

omit [NormedSpace ℝ E] in
theorem Icc_prod_chartSet_subset (hUW : Icc (0 : ℝ) 1 ×ˢ U ⊆ W) (e : OpenPartialHomeomorph M E) :
    Icc (0 : ℝ) 1 ×ˢ chartSet e U ⊆ chartSet (ℝ×' e) W :=
  fun _ hp => ⟨⟨trivial, hp.2.1⟩, hUW ⟨hp.1, hp.2.2⟩⟩

/-- The integral of a form of class `C^k` near `[0, 1] × U` is of class `C^k` on `U`. -/
theorem ContMDiffFormOn.mfibreIntegral (hβ : ContMDiffFormOn (𝓘(ℝ, ℝ).prod I) k β W)
    (hU : IsOpen U) (hUW : Icc (0 : ℝ) 1 ×ˢ U ⊆ W) (hk : k ≤ ∞) :
    ContMDiffFormOn I k (mfibreIntegral I β) U := by
  intro e he
  lift k to ℕ∞ using ne_top_of_le_ne_top (by simp) hk
  exact (contDiffOn_fibreIntegral (isOpen_chartSet e hU) (Icc_prod_chartSet_subset hUW e)
    (hβ _ (IsSmoothChart.refl.prod he))).congr fun y hy => formInChart_mfibreIntegral he β hy.1

/-- The pullback under the slice `i_t x = (t, x)`, in charts. -/
theorem formInChart_mpullbackForm_slice (he : IsSmoothChart I e) {m : ℕ}
    (β : ∀ p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p [⋀^Fin m]→L[ℝ] F) (t : ℝ) {y : E}
    (hy : y ∈ e.target) :
    formInChart I e (mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (t, x)) β) y =
      (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) β (t, y)).compContinuousLinearMap (.inr ℝ ℝ E) := by
  ext v
  refine congrArg (β (t, e.symm y)) (funext fun i => ?_)
  refine Eq.trans ?_ (chartDerivSymm_refl_prod he t hy (0, v i)).symm
  exact congrArg (fun L : E →L[ℝ] ℝ × E => L (chartDerivSymm I e y (v i))) mfderiv_prod_right

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [CompleteSpace F] {x : M}

/-- **The homotopy formula** `d (∫ β) + ∫ dβ = i₁^* β - i₀^* β` for a form `β` of positive degree
and class `C¹` near `[0, 1] × U`. -/
theorem mextDeriv_mfibreIntegral_add (hβ : ContMDiffFormOn (𝓘(ℝ, ℝ).prod I) 1 β W) (hW : IsOpen W)
    (hU : IsOpen U) (hUW : Icc (0 : ℝ) 1 ×ˢ U ⊆ W) (hx : x ∈ U) :
    mextDeriv I (mfibreIntegral I β) x + mfibreIntegral I (mextDeriv (𝓘(ℝ, ℝ).prod I) β) x =
      mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (1, x)) β x -
        mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (0, x)) β x := by
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hxe := mem_interiorChartAt_source (I := I) x
  set e := interiorChartAt I x
  have hy := e.map_source hxe
  have he' : IsSmoothChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) := IsSmoothChart.refl.prod he
  have h1 := extDeriv_fibreIntegral_add_fibreIntegral_extDeriv (isOpen_chartSet e hU)
    (isOpen_chartSet _ hW) (Icc_prod_chartSet_subset hUW e) (mem_chartSet_of_mem hxe hx) (hβ _ he')
  have h2 : fibreIntegral (extDeriv (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) β)) (e x) =
      formInChart I e (mfibreIntegral I (mextDeriv (𝓘(ℝ, ℝ).prod I) β)) (e x) := by
    rw [formInChart_mfibreIntegral he _ hy]
    exact integral_congr_ae (.of_forall fun t =>
      congrArg _ (formInChart_mextDeriv he' β (y := (t, e x)) ⟨trivial, hy⟩).symm)
  have h3 : extDeriv (fibreIntegral (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) β)) (e x) =
      formInChart I e (mextDeriv I (mfibreIntegral I β)) (e x) := by
    rw [formInChart_mextDeriv he _ hy]
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [e.open_target.mem_nhds hy] with y hy
    exact (formInChart_mfibreIntegral he β hy).symm
  rw [h2, h3, ← formInChart_mpullbackForm_slice he β 1 hy,
    ← formInChart_mpullbackForm_slice he β 0 hy] at h1
  exact (formInChart_apply_chart_inj he hxe
    (ω := fun x => mextDeriv I (mfibreIntegral I β) x +
      mfibreIntegral I (mextDeriv (𝓘(ℝ, ℝ).prod I) β) x)
    (ω' := fun x => mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (1, x)) β x -
      mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (0, x)) β x)).1 h1

/-- **The homotopy formula in degree 0**: `∫ df = f(1, ·) - f(0, ·)`. -/
theorem mfibreIntegral_mextDeriv_zero
    {f : ∀ p : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) p [⋀^Fin 0]→L[ℝ] F}
    (hf : ContMDiffFormOn (𝓘(ℝ, ℝ).prod I) 1 f W) (hW : IsOpen W)
    (hUW : Icc (0 : ℝ) 1 ×ˢ U ⊆ W) (hx : x ∈ U) :
    mfibreIntegral I (mextDeriv (𝓘(ℝ, ℝ).prod I) f) x =
      mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (1, x)) f x -
        mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (0, x)) f x := by
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hxe := mem_interiorChartAt_source (I := I) x
  set e := interiorChartAt I x
  have hy := e.map_source hxe
  have he' : IsSmoothChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) := IsSmoothChart.refl.prod he
  have h1 := fibreIntegral_extDeriv_zero (isOpen_chartSet _ hW) (Icc_prod_chartSet_subset hUW e)
    (mem_chartSet_of_mem hxe hx) (hf _ he')
  have h2 : fibreIntegral (extDeriv (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) f)) (e x) =
      formInChart I e (mfibreIntegral I (mextDeriv (𝓘(ℝ, ℝ).prod I) f)) (e x) := by
    rw [formInChart_mfibreIntegral he _ hy]
    exact integral_congr_ae (.of_forall fun t =>
      congrArg _ (formInChart_mextDeriv he' f (y := (t, e x)) ⟨trivial, hy⟩).symm)
  rw [h2, ← formInChart_mpullbackForm_slice he f 1 hy,
    ← formInChart_mpullbackForm_slice he f 0 hy] at h1
  exact (formInChart_apply_chart_inj he hxe
    (ω' := fun x => mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (1, x)) f x -
      mpullbackForm I (𝓘(ℝ, ℝ).prod I) (fun x => (0, x)) f x)).1 h1
