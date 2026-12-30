/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.LocalCompactness
import Geomlib.Hodge.Regularity
import Geomlib.Hodge.RiemannSurface
import Geomlib.Hodge.Surface
import Geomlib.Manifold.HolomorphicBundle
import Geomlib.Operators.Gap

/-!
# The operator `∂̄ + a` on a compact Riemann surface

Let `M` be a compact Riemann surface, `ι` a finite type and `a` a matrix of smooth forms of type
`(0,1)`. The operator `∂̄ + a` maps a smooth function `f` with values in `ℂ^ι` to the family of
forms `∂̄fᵢ + ∑ⱼ fⱼ aᵢⱼ`.

## Main results

* `RiemannSurface.dbarAdd`: the operator.
* `RiemannSurface.exists_dbarAdd_eq_iff`: **the range**. For smooth forms `βᵢ` of type `(0,1)` the
  equation `(∂̄ + a) f = β` has a smooth solution if and only if `∑ᵢ ∫ βᵢ ∧ wᵢ = 0` for all smooth
  forms `wᵢ` of type `(1,0)` with `dwⱼ = ∑ᵢ aᵢⱼ ∧ wᵢ`.
* `RiemannSurface.finiteDimensional_ker_dbarAdd`: **the kernel** has finite dimension.

The case `a = 0` with one function is `RiemannSurface.exists_dbar_eq_iff`.

## The proof

Choose a Hermitian metric. In `L²` the operator `∂̄` (`LpForm.dbar`) is closed and its domain is
compactly embedded, and `a` is a bounded operator. So `∂̄ + a` has a kernel of finite dimension and
a closed range (`LinearPMap.HasCompactEmbedding.vadd_clm`). A form `η` in `L²` that is orthogonal to
the range gives the forms `wᵢ`, the parts of type `(1,0)` of the conjugate components of `η`. In a
chart `wⱼ = gⱼ dz`, and `∂gⱼ/∂z̄ = ∑ᵢ aᵢⱼ gᵢ` weakly; this equation is elliptic, so `w` is smooth
(`IsWeakSolution.exists_contDiffOn_of_add`). In the same way solutions in `L²` are smooth.
-/

open MeasureTheory Set Filter Module Bundle
open scoped Manifold Topology ManifoldOrientation LinearPMap

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

/-! ### The Cauchy-Riemann operator on an open set of the plane -/

section plane

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

/-- The operator `∂/∂z̄ = (∂/∂x + i ∂/∂y) / 2` on functions on the plane with values in `F`. -/
private noncomputable def cauchyRiemann : VariableFirstOrder ℂ F F where
  symbol _ := (2⁻¹ : ℂ) • (ContinuousLinearMap.apply ℝ F (1 : ℂ) +
    Complex.I • ContinuousLinearMap.apply ℝ F Complex.I)
  potential _ := 0

variable {F}

private theorem cauchyRiemann_applyWith (u : ℂ → F) (u' : ℂ → ℂ →L[ℝ] F) (z : ℂ) :
    (cauchyRiemann F).applyWith u u' z = (2⁻¹ : ℂ) • (u' z 1 + Complex.I • u' z Complex.I) :=
  add_zero _

private theorem symbolAt_cauchyRiemann (z : ℂ) (ξ : ℂ →L[ℝ] ℝ) (v : F) :
    (cauchyRiemann F).symbolAt z ξ v =
      ((2⁻¹ : ℂ) * (ξ 1 + Complex.I * ξ Complex.I)) • v := by
  change (2⁻¹ : ℂ) • (ξ 1 • v + Complex.I • ξ Complex.I • v) = _
  rw [mul_smul, add_smul, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul, algebraMap_smul]

private theorem isSmoothOn_cauchyRiemann (Ω : Set ℂ) : (cauchyRiemann F).IsSmoothOn Ω :=
  ⟨contDiffOn_const, contDiffOn_const⟩

private theorem isEllipticOn_cauchyRiemann [FiniteDimensional ℝ F] {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    (cauchyRiemann F).IsEllipticOn Ω volume := by
  refine VariableFirstOrder.isEllipticOn_of_ellipticAt hΩ continuousOn_const continuousOn_const
    fun z _ => .of_injective fun ξ hξ => (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [symbolAt_cauchyRiemann, smul_eq_zero] at hv
  refine hv.resolve_left (mul_ne_zero (by norm_num) fun h => hξ ?_)
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.zero_re, Complex.add_im,
    Complex.mul_im, one_mul, zero_add, Complex.zero_im, innerSL_apply_apply, Complex.inner] at h1 h2
  exact Complex.ext (by simpa using h1) (by simpa using h2)

/-- **Regularity** for `∂u/∂z̄ = B u + f`, for functions with values in `F`. -/
private theorem exists_contDiffOn_of_cauchyRiemann [FiniteDimensional ℝ F] {Ω : Set ℂ} {u f : ℂ → F}
    {B : ℂ → F →L[ℝ] F}
    (h : (cauchyRiemann F).IsWeakSolution Ω u (fun z => B z (u z) + f z) volume)
    (hu : LocMemLpOn u 2 volume Ω) (hB : ContDiffOn ℝ ∞ B Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ v : ℂ → F, ContDiffOn ℝ ∞ v Ω ∧ (∀ᵐ z, z ∈ Ω → u z = v z) ∧ ∀ z ∈ Ω,
      (2⁻¹ : ℂ) • (fderiv ℝ v z 1 + Complex.I • fderiv ℝ v z Complex.I) = B z (v z) + f z := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨v, h1, h2, h3⟩ := h.exists_contDiffOn_of_add (isSmoothOn_cauchyRiemann Ω)
    (isEllipticOn_cauchyRiemann h.isOpen) hB hu hf
  exact ⟨v, h1, h2, fun z hz => (cauchyRiemann_applyWith v (fderiv ℝ v) z).symm.trans (h3 z hz)⟩

end plane

/-! ### Vector-valued forms and their coordinates -/

section coordinates

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- The linear map with the matrix `c` in the orthonormal basis `b`, as a real linear map. -/
private noncomputable def matCLM (b : OrthonormalBasis ι ℂ F) (c : ι → ι → ℂ) : F →L[ℝ] F :=
  ∑ i, ∑ j, c i j • ((innerSL ℂ (b j)).smulRight (b i)).restrictScalars ℝ

private theorem matCLM_apply (b : OrthonormalBasis ι ℂ F) (c : ι → ι → ℂ) (v : F) :
    matCLM b c v = ∑ i, (∑ j, c i j * inner ℂ (b j) v) • b i := by
  simp only [matCLM, _root_.sum_apply, Finset.sum_smul, mul_smul]
  rfl

private theorem inner_matCLM_apply (b : OrthonormalBasis ι ℂ F) (c : ι → ι → ℂ) (v : F) (i : ι) :
    inner ℂ (b i) (matCLM b c v) = ∑ j, c i j * inner ℂ (b j) v := by
  classical
  simp [matCLM_apply, inner_sum, inner_smul_right, b.inner_eq_ite]

private theorem contDiffOn_matCLM (b : OrthonormalBasis ι ℂ F) {c : ι → ι → ℂ → ℂ} {Ω : Set ℂ}
    (hc : ∀ i j, ContDiffOn ℝ ∞ (c i j) Ω) :
    ContDiffOn ℝ ∞ (fun z => matCLM b fun i j => c i j z) Ω :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hc i j).smul contDiffOn_const

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The form with values in `F` whose coordinates in the basis `b` are the given forms. -/
private noncomputable def vecForm (b : OrthonormalBasis ι ℂ F)
    (β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M) :
    TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] F :=
  ∑ i, ((ContinuousLinearMap.toSpanSingleton ℂ (b i)).restrictScalars
    ℝ).compContinuousAlternatingMap (β i x)

private theorem vecForm_apply (b : OrthonormalBasis ι ℂ F)
    (β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) : vecForm b β x v = ∑ i, β i x v • b i := by
  rw [vecForm, _root_.sum_apply]
  rfl

private theorem inner_vecForm_apply (b : OrthonormalBasis ι ℂ F)
    (β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) (i : ι) :
    inner ℂ (b i) (vecForm b β x v) = β i x v := by
  classical
  simp [vecForm_apply, inner_sum, inner_smul_right, b.inner_eq_ite]

private theorem inner_formInChart_vecForm (b : OrthonormalBasis ι ℂ F)
    (e : OpenPartialHomeomorph M ℂ) (β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ)
    (z : ℂ) (v : Fin 1 → ℂ) (i : ι) :
    inner ℂ (b i) (formInChart 𝓘(ℝ, ℂ) e (vecForm b β) z v) = formInChart 𝓘(ℝ, ℂ) e (β i) z v :=
  inner_vecForm_apply b β _ _ i

private theorem contMDiffFormOn_vecForm (b : OrthonormalBasis ι ℂ F) {k : WithTop ℕ∞}
    {β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hβ : ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) k (β i) univ) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) k (vecForm b β) univ :=
  ContMDiffFormOn.finset_sum _ fun i _ => (hβ i).clm_comp _

private theorem formInChart_vecForm (b : OrthonormalBasis ι ℂ F) (e : OpenPartialHomeomorph M ℂ)
    (β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (z : ℂ) (v : Fin 1 → ℂ) :
    formInChart 𝓘(ℝ, ℂ) e (vecForm b β) z v = ∑ i, formInChart 𝓘(ℝ, ℂ) e (β i) z v • b i :=
  vecForm_apply b β _ _

end coordinates

/-! ### From charts to the surface -/

section glue

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  [MeasurableSpace M] [BorelSpace M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n : ℕ} {μ : Measure M}

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
private theorem ae_chart (hμ : IsLocallyHaarOn 𝓘(ℝ, ℂ) univ μ) {e : OpenPartialHomeomorph M ℂ}
    (he : IsSmoothChart 𝓘(ℝ, ℂ) e) {P : M → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z : ℂ, z ∈ e.target → P (e.symm z) := by
  have h1 := (hμ.ae_chart_iff he).1 (h.mono fun x hx _ => hx)
  rw [chartSet_univ] at h1
  rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure ℂ) Measure.addHaar]
  exact Measure.ae_smul_measure h1 _

variable [SecondCountableTopology M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]

/-- A form that is almost everywhere smooth in the preferred charts is almost everywhere equal to a
smooth form. -/
private theorem exists_contMDiffFormOn_of_chartAt
    (hμ : IsLocallyHaarOn 𝓘(ℝ, ℂ) univ μ) {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] F}
    (h : ∀ x : M, ∃ v : ℂ → ℂ [⋀^Fin n]→L[ℝ] F, ContDiffOn ℝ ∞ v (chartAt ℂ x).target ∧
      ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target → formInChart 𝓘(ℝ, ℂ) (chartAt ℂ x) ω z = v z) :
    ∃ s : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] F, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ s univ ∧
      ∀ᵐ x ∂μ, ω x = s x := by
  obtain ⟨s, hs, h1, -⟩ := exists_contMDiffFormOn_of_locally (ω := ω) hμ subset_rfl fun x _ => by
    obtain ⟨v, hv, hv'⟩ := h x
    have he : IsSmoothChart 𝓘(ℝ, ℂ) (chartAt ℂ x) := isSmoothChart_chartAt x
    set e := chartAt ℂ x
    refine ⟨e.source, e.open_source, mem_chart_source ℂ x, subset_univ _,
      ofChart 𝓘(ℝ, ℂ) e v, ?_, ?_⟩
    · refine .of_charts le_rfl fun y hy => ⟨e, he, hy, ?_⟩
      have hy' := e.map_source hy
      refine (hv.contDiffAt (e.open_target.mem_nhds hy')).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hy'] with z hz
      exact formInChart_ofChart he v hz
    · refine (hμ.ae_chart_iff he).2 ?_
      rw [chartSet_univ, Measure.isAddLeftInvariant_eq_smul (Measure.addHaar : Measure ℂ) volume]
      refine Measure.ae_smul_measure (hv'.mono fun z hz hzt => ?_) _
      rw [← ofChart_formInChart he ω (e.map_target hzt), ofChart_of_mem he _ (e.map_target hzt),
        ofChart_of_mem he _ (e.map_target hzt), e.right_inv hzt, hz hzt]
  exact ⟨s, hs, h1.mono fun x hx => hx (mem_univ x)⟩

end glue

/-! ### The operators in `L²` -/

section L2

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]

local notation "vol" => riemannianVolume 𝓘(ℝ, ℂ) M

/-- The bounded operator `u ↦ ℓ(u) γ` for a continuous form `γ`. -/
private theorem exists_clm_smul (ℓ : F →L[ℂ] ℂ)
    {γ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] F}
    (hγ : ContMDiffFormOn 𝓘(ℝ, ℂ) 0 γ univ) :
    ∃ A : LpForm 𝓘(ℝ, ℂ) F 0 2 vol →L[ℂ] LpForm 𝓘(ℝ, ℂ) F 1 2 vol,
      ∀ u, ∀ᵐ x ∂vol, A u x = ℓ (u x 0) • γ x := by
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ x, formNorm (γ x) ≤ C := by
    have h1 : Continuous fun x => formNorm (γ x) :=
      continuousOn_univ.1 (hγ.continuousOn_formNorm ℝ isOpen_univ)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x =>
      ((le_abs_self _).trans (hC x (mem_univ x))).trans (le_max_left _ _)⟩
  have hle (u : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 0]→L[ℝ] F) (x : M) :
      formNorm (ℓ (u x 0) • γ x) ≤ ‖ℓ‖ * C * formNorm (u x) := by
    have h1 : formNorm (u x) = ‖u x 0‖ := by
      obtain ⟨f, rfl⟩ := mzeroForm_surjective (I := 𝓘(ℝ, ℂ)) u
      exact formNorm_mzeroForm f x
    rw [formNorm_smul, h1, mul_right_comm]
    exact mul_le_mul (ℓ.le_opNorm _) (hC x) (formNorm_nonneg _) (by positivity)
  have hmem (u : LpForm 𝓘(ℝ, ℂ) F 0 2 vol) :
      MemLpForm 𝓘(ℝ, ℂ) (fun x => ℓ (u x 0) • γ x) 2 vol := by
    refine u.memLpForm.of_le_mul ?_ (Eventually.of_forall (hle u))
    refine (hγ.memLpForm_of_compactSpace 2).aestronglyMeasurable.smul ?_
    obtain ⟨f, hf⟩ := mzeroForm_surjective (I := 𝓘(ℝ, ℂ)) (u : ∀ x : M, _)
    have h1 := u.memLpForm.aestronglyMeasurable
    rw [← hf] at h1 ⊢
    exact ℓ.continuous.comp_aestronglyMeasurable (aestronglyMeasurableForm_mzeroForm_iff.1 h1)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun u => (hmem u).toLp
      map_add' := fun u v => LpForm.ext ?_
      map_smul' := fun c u => LpForm.ext ?_ } (‖ℓ‖ * C) fun u => ?_, fun u =>
        LpForm.coeFn_toLp (hmem u)⟩
  · filter_upwards [LpForm.coeFn_toLp (hmem (u + v)), LpForm.coeFn_toLp (hmem u),
      LpForm.coeFn_toLp (hmem v), LpForm.coeFn_add (hmem u).toLp (hmem v).toLp,
      LpForm.coeFn_add u v] with x h1 h2 h3 h4 h5
    rw [h1, h4, h2, h3, h5, _root_.add_apply, map_add, add_smul]
  · filter_upwards [LpForm.coeFn_toLp (hmem (c • u)), LpForm.coeFn_toLp (hmem u),
      LpForm.coeFn_smul c (hmem u).toLp, LpForm.coeFn_smul c u] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, h2, h4, _root_.smul_apply, map_smul, smul_smul, smul_eq_mul]
  · have hB0 : 0 ≤ ‖ℓ‖ * C := by positivity
    change ‖(hmem u).toLp‖ ≤ _
    rw [LpForm.norm_toLp, LpForm.norm_def, ← ENNReal.toReal_ofReal hB0, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      u.memLpForm.memLp_formNorm.eLpNorm_lt_top.ne) (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hmem u).aestronglyMeasurable.formNorm ℝ) (Eventually.of_forall fun x => ?_) 2)
    rw [Real.norm_of_nonneg (formNorm_nonneg _), Real.norm_of_nonneg (formNorm_nonneg _)]
    exact hle u x

/-- The operator `u ↦ a u` of order 0, for a matrix `a` of continuous forms. -/
private theorem exists_clm_vecForm (b : OrthonormalBasis ι ℂ F)
    {a : ι → ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) 0 (a i j) univ) :
    ∃ A : LpForm 𝓘(ℝ, ℂ) F 0 2 vol →L[ℂ] LpForm 𝓘(ℝ, ℂ) F 1 2 vol, ∀ u, ∀ᵐ x ∂vol,
      A u x = vecForm b (fun i x => ∑ j, inner ℂ (b j) (u x 0) • a i j x) x := by
  choose A hA using fun j => exists_clm_smul (innerSL ℂ (b j))
    (contMDiffFormOn_vecForm b fun i => ha i j)
  refine ⟨∑ j, A j, fun u => ?_⟩
  rw [_root_.sum_apply]
  filter_upwards [LpForm.coeFn_sum Finset.univ fun j => A j u, ae_all_iff.2 fun j => hA j u]
    with x h1 h2
  rw [h1]
  ext v
  rw [_root_.sum_apply, vecForm_apply]
  simp only [h2, _root_.smul_apply, vecForm_apply, _root_.sum_apply, Finset.sum_smul,
    Finset.smul_sum, innerSL_apply_apply, smul_smul, smul_eq_mul]
  exact Finset.sum_comm

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] in
/-- The coordinates of the inner product of vector-valued forms. -/
private theorem formInner_vecForm (b : OrthonormalBasis ι ℂ F) {x : M}
    (α : TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] F)
    (β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) :
    formInner ℂ α (vecForm b β x) = ∑ i, formInner ℂ
      (((innerSL ℂ (b i)).restrictScalars ℝ).compContinuousAlternatingMap α) (β i x) := by
  have B := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ℂ) x)
  simp only [formInner_eq B, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vecForm_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, ← inner_conj_symm]
  rfl

end L2

/-! ### The adjoint equation -/

section adjoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The part of type `(1,0)` of a 1-form. -/
private noncomputable def holPart (α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M) :
    TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ :=
  (2⁻¹ : ℂ) • (α x - Complex.I • (α x).compContinuousLinearMap (tangentI x))

private theorem holPart_apply (α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    holPart α x ![v] = 2⁻¹ * (α x ![v] - Complex.I * α x ![tangentI x v]) := by
  have h1 : (fun i => tangentI x ((![v] : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) i)) =
      ![tangentI x v] := funext (Fin.forall_fin_one.2 rfl)
  change 2⁻¹ * (α x ![v] - Complex.I * α x fun i => tangentI x _) = _
  rw [h1]

private theorem oneForm_neg (α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (x : M)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) : α x ![-v] = -α x ![v] := by
  have h1 := (α x).map_smul_univ (fun _ => (-1 : ℝ)) ![v]
  rw [Fin.prod_univ_one, neg_one_smul] at h1
  rw [← h1]
  exact congrArg (α x) (funext (Fin.forall_fin_one.2 (neg_one_smul ℝ v).symm))

private theorem isOneZero_holPart (α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) :
    IsOneZero (holPart α) := fun x v => by
  rw [holPart_apply, holPart_apply, tangentI_tangentI, oneForm_neg]
  linear_combination (2⁻¹ * α x ![tangentI x v]) * Complex.I_mul_I

private theorem holPart_eq_self {α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (h : IsOneZero α) : holPart α = α := by
  funext x
  ext v
  have h1 : v = ![v 0] := funext (Fin.forall_fin_one.2 rfl)
  rw [h1, holPart_apply, h]
  linear_combination (-2⁻¹ * α x ![v 0]) * Complex.I_mul_I

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

private theorem contMDiffFormOn_holPart {k : WithTop ℕ∞} (hk : k ≤ ∞)
    {α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (h : ContMDiffFormOn 𝓘(ℝ, ℂ) k α univ) : ContMDiffFormOn 𝓘(ℝ, ℂ) k (holPart α) univ :=
  (h.sub ((h.comp_tangentI hk).const_smul Complex.I)).const_smul (2⁻¹ : ℂ)

private theorem pairing_aux {ψ α : (Fin 1 → ℂ) → ℂ} {p c d : ℂ}
    (h : ∀ w : ℂ, ψ ![w] = p * starRingEnd ℂ w) (h' : ∀ w : ℂ, α ![w] = w.re • c + w.im • d)
    (v w : ℂ) : α ![v] * (Complex.I * ψ ![w]) - α ![w] * (Complex.I * ψ ![v]) =
      -Complex.I * (ψ ![v] * (2⁻¹ * (α ![w] - Complex.I * α ![Complex.I * w])) -
        ψ ![w] * (2⁻¹ * (α ![v] - Complex.I * α ![Complex.I * v]))) := by
  simp only [h, h', Complex.real_smul]
  have h1 (z : ℂ) : starRingEnd ℂ z = z.re - z.im * Complex.I := by
    apply Complex.ext <;> simp
  have h2 (z : ℂ) : (Complex.I * z).re = -z.im := by simp
  have h3 (z : ℂ) : (Complex.I * z).im = z.re := by simp
  rw [h1, h1, h2, h2, h3, h3, Complex.ofReal_neg, Complex.ofReal_neg]
  linear_combination (2⁻¹ * Complex.I * p * d * (w.re * v.im - v.re * w.im)) * Complex.I_mul_I

variable [CompactSpace M] [T2Space M]

/-- The inner product with a form `ψ` of type `(0,1)` as an integral of a product. -/
private theorem integral_formInner_eq [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
    (hg : IsHermitianMetric M) (α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ)
    {ψ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} (hψ : IsZeroOne ψ) :
    ∫ x, formInner ℂ (α x) (ψ x) ∂riemannianVolume 𝓘(ℝ, ℂ) M =
      -Complex.I * integral (wedge ψ (holPart (conjForm α))) := by
  rw [integral_formInner_eq_integral_wedge hg, ← integral_smul]
  congr 1
  funext x
  ext v
  have h1 (w : TangentSpace 𝓘(ℝ, ℂ) x) :
      (-(ψ x).compContinuousLinearMap (tangentI x)) ![w] = Complex.I * ψ x ![w] := by
    have h2 : (fun i => tangentI x ((![w] : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) x) i)) =
      ![tangentI x w] := funext (Fin.forall_fin_one.2 rfl)
    change -(ψ x fun i => tangentI x _) = _
    rw [h2, hψ]
    ring
  rw [_root_.smul_apply, wedge_apply, wedge_apply, h1, h1, holPart_apply, holPart_apply,
    smul_eq_mul]
  let γ : ℂ [⋀^Fin 1]→L[ℝ] ℂ := conjForm α x
  exact pairing_aux (α := γ) (fun w => DFunLike.congr_fun (IsZeroOne.eq_smul_dzbar hψ x) ![w])
    (fun w => oneForm_apply_eq γ ![w]) (v 0) (v 1)

/-- The integral of `ψ ∧ w` in a chart, if `ψ` is zero outside it. -/
private theorem integral_wedge_chart {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M)
    {ψ w : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} (hψ : IsZeroOne ψ)
    (hw : IsOneZero w) (h : ∀ x ∉ e.source, ψ x = 0) :
    integral (wedge ψ w) = 2 * Complex.I * ∫ z in e.target,
      formInChart 𝓘(ℝ, ℂ) e ψ z ![1] * formInChart 𝓘(ℝ, ℂ) e w z ![1] := by
  rw [integral_eq_setIntegral he, ← integral_const_mul]
  · refine setIntegral_congr_fun e.open_target.measurableSet fun z hz => ?_
    have h1 : formInChart 𝓘(ℝ, ℂ) e (wedge ψ w) z ![1, Complex.I] =
        formInChart 𝓘(ℝ, ℂ) e ψ z ![1] * formInChart 𝓘(ℝ, ℂ) e w z ![Complex.I] -
          formInChart 𝓘(ℝ, ℂ) e ψ z ![Complex.I] * formInChart 𝓘(ℝ, ℂ) e w z ![1] := by
      rw [formInChart_apply_one, formInChart_apply_one, formInChart_apply_one,
        formInChart_apply_one, formInChart_apply, wedge_apply]
      rfl
    have h2 := DFunLike.congr_fun (hψ.formInChart_eq he hz) ![Complex.I]
    have h3 := DFunLike.congr_fun (hw.formInChart_eq he hz) ![Complex.I]
    simp only [_root_.smul_apply, dz_apply, dzbar_apply, Matrix.cons_val_fin_one, smul_eq_mul,
      Complex.conj_I] at h2 h3
    refine h1.trans ?_
    rw [h2, h3]
    ring
  · intro x hx
    ext v
    rw [wedge_apply, h x hx]
    simp

end adjoint

/-! ### The operator -/

section operator

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {ι : Type*} [Fintype ι]

/-- **The operator `∂̄ + a`** on functions with values in `ℂ^ι`, where `a` is a matrix of 1-forms:
the component `i` of `(∂̄ + a) f` is `∂̄fᵢ + ∑ⱼ fⱼ aᵢⱼ`. -/
noncomputable def dbarAdd (a : ι → ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ)
    (f : ι → M → ℂ) (i : ι) (x : M) : TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ :=
  dbar (f i) x + ∑ j, f j x • a i j x

variable {a : ι → ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} {f : ι → M → ℂ}

theorem isZeroOne_dbarAdd (ha : ∀ i j, IsZeroOne (a i j)) (i : ι) :
    IsZeroOne (dbarAdd a f i) := fun x v => by
  simp only [dbarAdd, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, isZeroOne_dbar _ x v,
    ha i _ x v, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

theorem contMDiffFormOn_dbarAdd (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) (i : ι) :
    ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (dbarAdd a f i) univ :=
  (contMDiffFormOn_dbar (hf i)).add (ContMDiffFormOn.finset_sum _ fun j _ =>
    (ha i j).smul_complex le_rfl (hf j).contMDiffOn)

private theorem formInChart_dbarAdd {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) (i : ι) {z : ℂ} (hz : z ∈ e.target) :
    formInChart 𝓘(ℝ, ℂ) e (dbarAdd a f i) z ![1] =
      2⁻¹ * (fderiv ℝ (f i ∘ e.symm) z 1 + Complex.I * fderiv ℝ (f i ∘ e.symm) z Complex.I) +
        ∑ j, f j (e.symm z) * formInChart 𝓘(ℝ, ℂ) e (a i j) z ![1] := by
  have h1 := DFunLike.congr_fun (formInChart_dbar he (isSmoothChart he) (f i) hz) ![1]
  rw [_root_.smul_apply, dzbar_apply, Matrix.cons_val_fin_one, map_one (starRingEnd ℂ),
    smul_eq_mul, mul_one, formInChart_apply_one] at h1
  simp only [← h1, formInChart_apply_one, dbarAdd, _root_.add_apply, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul]

variable [T2Space M]

/-- The extension of a test function in a chart by zero. -/
private theorem exists_extend {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) {φ : ℂ → ℝ} (hφ : IsTestFunction e.target φ) :
    ∃ g : M → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ z ∈ e.target, g (e.symm z) = φ z) ∧
      ∀ x ∉ e.source, g =ᶠ[𝓝 x] fun _ => 0 := by
  classical
  let g : M → ℂ := fun x => if x ∈ e.source then (φ (e x) : ℂ) else 0
  let K := e.symm '' tsupport φ
  have hK : IsClosed K := (hφ.hasCompactSupport.isCompact.image_of_continuousOn
    (e.continuousOn_symm.mono hφ.tsupport_subset)).isClosed
  have h0 : ∀ x ∉ K, g =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    by_cases hye : y ∈ e.source
    · refine (ite_eq_left hye).trans ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => hy ⟨e y, h, e.left_inv hye⟩,
        Complex.ofReal_zero]
    · exact ite_eq_right hye
  have hKe : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hφ.tsupport_subset hz)
  refine ⟨g, fun x => ?_, fun z hz => ?_, fun x hx => h0 x fun h => hx (hKe h)⟩
  · by_cases hx : x ∈ K
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e x :=
        ((isSmoothChart he).contMDiffOn x (hKe hx)).contMDiffAt (e.open_source.mem_nhds (hKe hx))
      have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z => (φ z : ℂ) :=
        (Complex.ofRealCLM.contDiff.comp hφ.contDiff).contMDiff
      refine ((h2 (e x)).comp x h1).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds (hKe hx)] with y hy
      exact ite_eq_left hy
    · exact contMDiffAt_const.congr_of_eventuallyEq (h0 x hx)
  · change (if _ then _ else _) = _
    rw [ite_eq_left (e.map_target hz), e.right_inv hz]

variable [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- **The adjoint equation in a chart.** If the forms `wᵢ` of type `(1,0)` are orthogonal to the
range of `∂̄ + a`, their coefficients `gⱼ` satisfy `∂gⱼ/∂z̄ = ∑ᵢ aᵢⱼ gᵢ` weakly. -/
private theorem isWeakSolution_of_integral [FiniteDimensional ℝ F] (b : OrthonormalBasis ι ℂ F)
    {e : OpenPartialHomeomorph M ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M)
    (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ) (ha' : ∀ i j, IsZeroOne (a i j))
    {w : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} (hw : ∀ i, IsOneZero (w i))
    (hloc : LocMemLpOn (fun z => formInChart 𝓘(ℝ, ℂ) e (vecForm b w) z ![1]) 2 volume e.target)
    (h : ∀ f : ι → M → ℂ, (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) →
      ∑ i, integral (wedge (dbarAdd a f i) (w i)) = 0) :
    (cauchyRiemann F).IsWeakSolution e.target
      (fun z => formInChart 𝓘(ℝ, ℂ) e (vecForm b w) z ![1])
      (fun z => matCLM b (fun j i => formInChart 𝓘(ℝ, ℂ) e (a i j) z ![1])
        (formInChart 𝓘(ℝ, ℂ) e (vecForm b w) z ![1])) volume := by
  classical
  have := FiniteDimensional.completeSpace ℝ F
  set g : ℂ → F := fun z => formInChart 𝓘(ℝ, ℂ) e (vecForm b w) z ![1]
  set α : ι → ι → ℂ → ℂ := fun i j z => formInChart 𝓘(ℝ, ℂ) e (a i j) z ![1]
  have hα (i j) : ContDiffOn ℝ ∞ (α i j) e.target := by
    have h1 := ha i j e (isSmoothChart he)
    rw [chartSet_univ] at h1
    exact (ContinuousAlternatingMap.apply ℝ ℂ ℂ ![1]).contDiff.comp_contDiffOn h1
  have hgl := hloc.locallyIntegrableOn one_le_two e.open_target
  have hC : ContinuousOn (fun z => matCLM b fun j i => α i j z) e.target :=
    (contDiffOn_matCLM b fun j i => hα i j).continuousOn
  have hgi (i : ι) (z : ℂ) : inner ℂ (b i) (g z) = formInChart 𝓘(ℝ, ℂ) e (w i) z ![1] :=
    inner_vecForm_apply b w _ _ i
  refine ⟨e.open_target, hgl, (hloc.clm_apply hC).locallyIntegrableOn one_le_two e.open_target,
    fun φ hφ => ?_⟩
  have i1 := hφ.integrable_smul_clm_apply hgl hC
  have i2 := (cauchyRiemann F).integrable_test e.open_target contDiffOn_const continuousOn_const
    hgl hφ
  have hS (z : ℂ) : φ z • ((cauchyRiemann F).potential z (g z) -
      (cauchyRiemann F).divSymbol z (g z)) - (cauchyRiemann F).symbolAt z (fderiv ℝ φ z) (g z) =
        -(((2⁻¹ : ℂ) * (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I)) • g z) := by
    rw [symbolAt_cauchyRiemann, VariableFirstOrder.divSymbol_eq_zero _ (fderiv_const_apply _)]
    simp [cauchyRiemann]
  simp only [hS] at i2 ⊢
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  refine InnerProductSpace.ext_inner_left_basis b.toBasis fun j => ?_
  rw [b.coe_toBasis, inner_zero_right]
  refine (integral_inner (𝕜 := ℂ) (i1.sub i2) (b j)).symm.trans ?_
  set P : ℂ → ℂ := fun z => (2⁻¹ : ℂ) * (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I)
  let q : ι → ℂ → ℂ := fun i z => ((if i = j then P z else 0) + φ z * α i j z) *
    formInChart 𝓘(ℝ, ℂ) e (w i) z ![1]
  have hq0 (i : ι) (z : ℂ) (hz : z ∉ e.target) : q i z = 0 := by
    have h1 : z ∉ tsupport φ := fun h2 => hz (hφ.tsupport_subset h2)
    have h2 : fderiv ℝ φ z = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => h1 (tsupport_fderiv_subset ℝ h3)
    simp [q, P, h2, image_eq_zero_of_notMem_tsupport h1]
  have hqi (i : ι) : Integrable (q i) := by
    have h1 : Integrable fun z => P z * formInChart 𝓘(ℝ, ℂ) e (w j) z ![1] := by
      refine (i2.neg.const_inner (𝕜 := ℂ) (b j)).congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.neg_apply, neg_neg, inner_smul_right, hgi]
      rfl
    have h2 : Integrable fun z => φ z • (α i j z • ContinuousLinearMap.id ℝ ℂ)
        (formInChart 𝓘(ℝ, ℂ) e (w i) z ![1]) := by
      refine hφ.integrable_smul_clm_apply ?_ ((hα i j).continuousOn.smul continuousOn_const)
      exact (((hloc.clm_comp ((innerSL ℂ (b i)).restrictScalars ℝ))).congr_ae
        (Eventually.of_forall fun z _ => hgi i z)).locallyIntegrableOn one_le_two e.open_target
    by_cases hij : i = j
    · subst hij
      refine (h1.add h2).congr (Eventually.of_forall fun z => ?_)
      simp [q, add_mul, mul_assoc]
    · refine h2.congr (Eventually.of_forall fun z => ?_)
      simp [q, hij, mul_assoc]
  have h1 (z : ℂ) : inner ℂ (b j) (((fun z => φ z • matCLM b (fun j i => α i j z) (g z)) -
      fun z => -(P z • g z)) z) = ∑ i, q i z := by
    simp only [Pi.sub_apply, sub_neg_eq_add, inner_add_right, inner_smul_right, hgi, q, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← algebraMap_smul ℂ (φ z), inner_matCLM_apply, Finset.mul_sum, Complex.coe_algebraMap,
      mul_assoc]
    exact add_comm _ _
  refine (integral_congr_ae (Eventually.of_forall h1)).trans ?_
  rw [integral_finsetSum _ fun i _ => hqi i]
  obtain ⟨G, hG, hG1, hG2⟩ := exists_extend he hφ
  let f : ι → M → ℂ := fun i => if i = j then G else fun _ => 0
  have hf (i : ι) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i) := by
    by_cases hij : i = j
    · simpa [f, hij] using hG
    · simpa [f, hij] using contMDiff_const
  have hf0 (i : ι) (x : M) (hx : x ∉ e.source) : f i =ᶠ[𝓝 x] fun _ => 0 := by
    by_cases hij : i = j
    · simpa [f, hij] using hG2 x hx
    · simp [f, hij]
  have h2 := h f hf
  have h3 (i : ι) : integral (wedge (dbarAdd a f i) (w i)) = 2 * Complex.I * ∫ z, q i z := by
    rw [integral_wedge_chart he (isZeroOne_dbarAdd ha' i) (hw i) fun x hx => ?_,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (hq0 i)]
    · congr 1
      refine setIntegral_congr_fun e.open_target.measurableSet fun z hz => ?_
      rw [formInChart_dbarAdd he i hz]
      congr 1
      have h4 : f i ∘ e.symm =ᶠ[𝓝 z] if i = j then fun z => (φ z : ℂ) else fun _ => 0 := by
        filter_upwards [e.open_target.mem_nhds hz] with y hy
        by_cases hij : i = j
        · simp [f, hij, hG1 y hy]
        · simp [f, hij]
      have h5 : HasFDerivAt (fun z => (φ z : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ φ z) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z (hφ.contDiff.differentiable (by simp) z).hasFDerivAt
      congr 1
      · rw [h4.fderiv_eq]
        by_cases hij : i = j
        · simp [hij, h5.fderiv, P]
        · simp [hij]
      · rw [Finset.sum_eq_single j]
        · simp [f, hG1 z hz, α]
        · intro k _ hk
          simp [f, hk]
        · simp
    · rw [dbarAdd, dbar_congr (hf0 i x hx), dbar_const, zero_add]
      exact Finset.sum_eq_zero fun k _ => by rw [(hf0 k x hx).self_of_nhds, zero_smul]
  simp only [h3, ← Finset.mul_sum] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by simp)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]

local notation "vol" => riemannianVolume 𝓘(ℝ, ℂ) M

omit [T2Space M] [CompactSpace M] [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F] in
private theorem locMemLpOn_formInChart {n : ℕ}
    {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin n]→L[ℝ] F} (h : MemLpForm 𝓘(ℝ, ℂ) ω 2 vol)
    {e : OpenPartialHomeomorph M ℂ} (he : IsSmoothChart 𝓘(ℝ, ℂ) e) (v : Fin n → ℂ) :
    LocMemLpOn (fun z => formInChart 𝓘(ℝ, ℂ) e ω z v) 2 volume e.target := by
  have h1 := (h.locMemLpFormOn univ).locMemLpOn_formInLinearChart two_ne_zero isOpen_univ he
    (ContinuousLinearEquiv.refl ℝ ℂ)
  rw [chartSet_univ] at h1
  exact h1.clm_comp (ContinuousAlternatingMap.apply ℝ ℂ F v)

/-- **Regularity for the adjoint equation**: forms `wᵢ` of type `(1,0)` in `L²` that are orthogonal
to the range of `∂̄ + a` are almost everywhere equal to smooth forms. -/
private theorem exists_smooth_adjoint [FiniteDimensional ℝ F] (b : OrthonormalBasis ι ℂ F)
    (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ) (ha' : ∀ i j, IsZeroOne (a i j))
    {w : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} (hw : ∀ i, IsOneZero (w i))
    (hw2 : MemLpForm 𝓘(ℝ, ℂ) (vecForm b w) 2 vol)
    (h : ∀ f : ι → M → ℂ, (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) →
      ∑ i, integral (wedge (dbarAdd a f i) (w i)) = 0) :
    ∃ s : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ,
      (∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (s i) univ) ∧ ∀ i, ∀ᵐ x ∂vol, w i x = s i x := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨S, hS, h1⟩ := exists_contMDiffFormOn_of_chartAt
    (isLocallyHaarOn_riemannianVolume (I := 𝓘(ℝ, ℂ)) (M := M)) (ω := vecForm b w) fun x => by
      have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := 1) x
      set e := chartAt ℂ x
      have hloc := locMemLpOn_formInChart hw2 (isSmoothChart he) ![1]
      have h2 := isWeakSolution_of_integral b he ha ha' hw hloc h
      obtain ⟨v, hv, h3, -⟩ := exists_contDiffOn_of_cauchyRiemann (f := fun _ => 0)
        (h2.congr_ae (Eventually.of_forall fun _ _ => rfl)
          (Eventually.of_forall fun _ _ => (add_zero _).symm)) hloc
        (contDiffOn_matCLM b fun j i => by
          have h1 := ha i j e (isSmoothChart he)
          rw [chartSet_univ] at h1
          exact (ContinuousAlternatingMap.apply ℝ ℂ ℂ ![1]).contDiff.comp_contDiffOn h1)
        contDiffOn_const
      refine ⟨fun z => ∑ i, (innerSL ℂ (b i) (v z)) • ((ContinuousLinearMap.toSpanSingleton ℂ
        (b i)).restrictScalars ℝ).compContinuousAlternatingMap dz, ContDiffOn.sum fun i _ =>
          (((innerSL ℂ (b i)).restrictScalars ℝ).contDiff.comp_contDiffOn hv).smul
            contDiffOn_const, h3.mono fun z hz hze => ?_⟩
      ext u
      rw [formInChart_vecForm, _root_.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hz hze, innerSL_apply_apply, inner_formInChart_vecForm, (hw i).formInChart_eq he hze]
      simp only [_root_.smul_apply, dz_apply, Matrix.cons_val_fin_one, smul_eq_mul, mul_one,
        mul_smul]
      rfl
  refine ⟨fun i x => ((innerSL ℂ (b i)).restrictScalars ℝ).compContinuousAlternatingMap (S x),
    fun i => hS.clm_comp _, fun i => h1.mono fun x hx => ?_⟩
  ext u
  change w i x u = inner ℂ (b i) (S x u)
  rw [← hx, inner_vecForm_apply]

omit [T2Space M] [CompactSpace M] in
/-- **Regularity for the equation `∂̄u + a u = β`** for functions in `L²`. -/
private theorem exists_smooth_solution [FiniteDimensional ℝ F] (b : OrthonormalBasis ι ℂ F)
    (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ)
    {β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hβ : ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (β i) univ) {u : LpForm 𝓘(ℝ, ℂ) F 0 2 vol}
    {v : LpForm 𝓘(ℝ, ℂ) F 1 2 vol} (hu : MHasWeakExtDeriv 𝓘(ℝ, ℂ) univ u v)
    (h : ∀ᵐ x ∂vol, (2⁻¹ : ℂ) • (v x + Complex.I • (v x).compContinuousLinearMap (tangentI x)) =
      vecForm b (fun i x => β i x - ∑ j, inner ℂ (b j) (u x 0) • a i j x) x) :
    ∃ f : M → F, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ f ∧ ∀ᵐ x ∂vol, u x = mzeroForm 𝓘(ℝ, ℂ) f x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := isLocallyHaarOn_riemannianVolume (I := 𝓘(ℝ, ℂ)) (M := M)
  obtain ⟨S, hS, h1⟩ := exists_contMDiffFormOn_of_chartAt hμ (ω := u) fun x => by
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := 1) x
    set e := chartAt ℂ x
    have hs := isSmoothChart he
    have hc {γ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
        (hγ : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ γ univ) :
        ContDiffOn ℝ ∞ (fun z => formInChart 𝓘(ℝ, ℂ) e γ z ![1]) e.target := by
      have h1 := hγ e hs
      rw [chartSet_univ] at h1
      exact (ContinuousAlternatingMap.apply ℝ ℂ ℂ ![1]).contDiff.comp_contDiffOn h1
    have hloc := locMemLpOn_formInChart u.memLpForm hs 0
    set u₀ : ℂ → F := fun z => formInChart 𝓘(ℝ, ℂ) e u z 0
    have hw : HasWeakFDeriv e.target u₀ (fun z =>
        (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ F (0 : Fin 1)).symm
          (formInChart 𝓘(ℝ, ℂ) e v z)) volume := by
      have h2 := hu.inLinearChart hs (ContinuousLinearEquiv.refl ℝ ℂ)
      rw [chartSet_univ] at h2
      refine h2.congr (fun z _ => ?_) fun z _ => ?_
      · ext t
        exact congrArg (formInChart 𝓘(ℝ, ℂ) e u z) (Subsingleton.elim _ _)
      · ext t
        exact congrArg (formInChart 𝓘(ℝ, ℂ) e v z) (funext (Fin.forall_fin_one.2 rfl))
    have hB := contDiffOn_matCLM b fun i j => (hc (ha i j)).neg
    have hf₀ : ContDiffOn ℝ ∞ (fun z => ∑ i, formInChart 𝓘(ℝ, ℂ) e (β i) z ![1] • b i) e.target :=
      ContDiffOn.sum fun i _ => (hc (hβ i)).smul contDiffOn_const
    have h2 := VariableFirstOrder.IsWeakSolution.of_hasWeakFDeriv (P := cauchyRiemann F) hw
      contDiffOn_const continuousOn_const (((hloc.clm_apply hB.continuousOn).add
        (.of_continuousOn hf₀.continuousOn)).locallyIntegrableOn one_le_two e.open_target) (by
      filter_upwards [ae_chart hμ hs h] with z hz hze
      have h3 := DFunLike.congr_fun (hz hze) ![chartDerivSymm 𝓘(ℝ, ℂ) e z 1]
      have h4 := chartDerivSymm_I_mul he hze 1
      rw [mul_one] at h4
      rw [cauchyRiemann_applyWith, matCLM_apply]
      refine Eq.trans ?_ (h3.trans ?_)
      · have h5 (y : ℂ) : (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ F (0 : Fin 1)).symm
            (formInChart 𝓘(ℝ, ℂ) e v z) y = v (e.symm z) ![chartDerivSymm 𝓘(ℝ, ℂ) e z y] :=
          congrArg (v (e.symm z)) (funext (Fin.forall_fin_one.2 rfl))
        rw [h5, h5, h4]
        refine congrArg (fun y : F => (2⁻¹ : ℂ) •
          (v (e.symm z) ![chartDerivSymm 𝓘(ℝ, ℂ) e z 1] + Complex.I • y)) ?_
        exact congrArg (v (e.symm z)) (funext (Fin.forall_fin_one.2 rfl))
      · rw [vecForm_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← add_smul, _root_.sub_apply, _root_.sum_apply, formInChart_apply_one, sub_eq_neg_add,
          ← Finset.sum_neg_distrib]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        have h6 : u (e.symm z) 0 = u₀ z := congrArg (u (e.symm z)) (Subsingleton.elim _ _)
        rw [_root_.smul_apply, formInChart_apply_one, smul_eq_mul, neg_mul, mul_comm, h6])
    obtain ⟨g, hg, h3, -⟩ := exists_contDiffOn_of_cauchyRiemann h2 hloc hB hf₀
    refine ⟨zeroForm g, (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ F
      (Fin 0)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hg, h3.mono fun z hz hze => ?_⟩
    ext t
    rw [zeroForm_apply, ← hz hze]
    exact congrArg (formInChart 𝓘(ℝ, ℂ) e u z) (Subsingleton.elim _ _)
  obtain ⟨f, rfl⟩ := mzeroForm_surjective S
  exact ⟨f, contMDiffOn_univ.1 ((contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).1 hS), h1⟩

/-! ### The operator on `L²` -/

variable [CompleteSpace F]

local notation "𝔬" => ManifoldOrientation.isOrientationOn (complexOrientation M)

local notation "𝔥" => (Complex.finrank_real_complex.symm : 1 + 1 = finrank ℝ ℂ)

omit [T2Space M] [CompactSpace M] in
private theorem ae_dbar_apply (hg : IsHermitianMetric M)
    (u : (LpForm.extDeriv 𝓘(ℝ, ℂ) F 0 2 vol univ ℂ).domain) :
    ∀ᵐ x ∂vol, LpForm.dbar F 𝔬 𝔥 u x = (2⁻¹ : ℂ) •
      (LpForm.extDeriv 𝓘(ℝ, ℂ) F 0 2 vol univ ℂ u x + Complex.I • (LpForm.extDeriv 𝓘(ℝ, ℂ) F 0 2 vol
        univ ℂ u x).compContinuousLinearMap (tangentI x)) := by
  set v := LpForm.extDeriv 𝓘(ℝ, ℂ) F 0 2 vol univ ℂ u
  rw [LpForm.dbar_apply, LpForm.starProjection_zeroOne]
  filter_upwards [
    LpForm.coeFn_smul (2⁻¹ : ℂ) (v - Complex.I • LpForm.hodgeStar ℂ 𝔬 (by simp) 𝔥 v),
    LpForm.coeFn_sub v (Complex.I • LpForm.hodgeStar ℂ 𝔬 (by simp) 𝔥 v),
    LpForm.coeFn_smul Complex.I (LpForm.hodgeStar ℂ 𝔬 (by simp) 𝔥 v),
    LpForm.coeFn_hodgeStar (𝕜 := ℂ) 𝔬 (by simp) 𝔥 v] with x h2 h3 h4 h5
  rw [h2, h3, h4, h5, formStar_eq_neg_comp hg, smul_neg, sub_neg_eq_add]

private theorem hasCompactEmbedding_dbar [FiniteDimensional ℂ F] :
    (LpForm.dbar F 𝔬 𝔥).HasCompactEmbedding := by
  refine LinearPMap.hasCompactEmbedding_iff_seq.2 fun u C h1 h3 => ?_
  refine LinearPMap.hasCompactEmbedding_iff_seq.1 (LpForm.hasCompactEmbedding_extDeriv_zero
    (𝕜 := ℂ) isLocallyHaarOn_riemannianVolume) u (2 * C) (fun n => ?_) fun n => ?_
  · have h3 := (norm_nonneg _).trans (h1 n)
    linarith [h1 n]
  · have h4 := LpForm.norm_extDeriv_sq (ho := 𝔬) (h := 𝔥) hasSmallCutoffs_of_compactSpace (u n)
    have h5 := norm_nonneg (LpForm.dbar F 𝔬 𝔥 (u n))
    have h6 := h3 n
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [h4]
    nlinarith

/-- A smooth function `f` with values in `ℂ^ι` as an element of the domain of `∂̄`. -/
private theorem exists_domain_eq (hg : IsHermitianMetric M) (b : OrthonormalBasis ι ℂ F)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) :
    ∃ u : (LpForm.extDeriv 𝓘(ℝ, ℂ) F 0 2 vol univ ℂ).domain,
      (∀ᵐ x ∂vol, (u : LpForm 𝓘(ℝ, ℂ) F 0 2 vol) x =
        mzeroForm 𝓘(ℝ, ℂ) (fun x => ∑ i, f i x • b i) x) ∧
      ∀ᵐ x ∂vol, LpForm.dbar F 𝔬 𝔥 u x = vecForm b (fun i => dbar (f i)) x := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := 𝓘(ℝ, ℂ)) (M := M)
  let T (i : ι) : ℂ →L[ℝ] F := (ContinuousLinearMap.toSpanSingleton ℂ (b i)).restrictScalars ℝ
  have h0 : mzeroForm 𝓘(ℝ, ℂ) (fun x => ∑ i, f i x • b i) =
      fun x => ∑ i, (T i).compContinuousAlternatingMap (mzeroForm 𝓘(ℝ, ℂ) (f i) x) := by
    funext x
    ext v
    rw [_root_.sum_apply]
    rfl
  have h1 (i : ι) : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (mzeroForm 𝓘(ℝ, ℂ) (f i)) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2 (hf i).contMDiffOn
  have h2 (i : ι) : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) (f i))) univ := by
    rw [← mextDeriv_mzeroForm]
    exact (h1 i).mextDeriv isOpen_univ (by simp)
  have h3 : MHasWeakExtDeriv 𝓘(ℝ, ℂ) univ (mzeroForm 𝓘(ℝ, ℂ) fun x => ∑ i, f i x • b i)
      (vecForm b fun i => moneForm 𝓘(ℝ, ℂ) (mvfderiv 𝓘(ℝ, ℂ) (f i))) := by
    rw [h0]
    refine MHasWeakExtDeriv.sum _ isOpen_univ fun i _ => ?_
    have h4 := MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ ((h1 i).of_le (by simp : 1 ≤ ∞))
    rw [mextDeriv_mzeroForm] at h4
    exact h4.clm_comp (T i)
  have h4 : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (mzeroForm 𝓘(ℝ, ℂ) fun x => ∑ i, f i x • b i) univ := by
    rw [h0]
    exact ContMDiffFormOn.finset_sum _ fun i _ => (h1 i).clm_comp (T i)
  have m1 := (h4.of_le (by simp : 0 ≤ ∞)).memLpForm_of_compactSpace (μ := vol) 2
  have m2 := ((contMDiffFormOn_vecForm b h2).of_le
    (by simp : 0 ≤ ∞)).memLpForm_of_compactSpace (μ := vol) 2
  obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_iff _).1
    (LpForm.toLp_mem_graph_extDeriv (𝕜 := ℂ) hμ h3 m1 m2)
  refine ⟨u, ?_, ?_⟩
  · rw [hu1]
    exact LpForm.coeFn_toLp m1
  · filter_upwards [ae_dbar_apply hg u, LpForm.coeFn_toLp m2] with x h5 h6
    rw [h5, hu2, h6]
    ext v
    change (2⁻¹ : ℂ) • (vecForm b _ x v + Complex.I • vecForm b _ x fun i => tangentI x (v i)) = _
    rw [vecForm_apply, vecForm_apply, vecForm_apply, Finset.smul_sum, ← Finset.sum_add_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dbar_apply, mul_smul, add_smul, mul_smul]
    rfl

private theorem exists_domain_eq_dbarAdd (hg : IsHermitianMetric M) (b : OrthonormalBasis ι ℂ F)
    {A : LpForm 𝓘(ℝ, ℂ) F 0 2 vol →L[ℂ] LpForm 𝓘(ℝ, ℂ) F 1 2 vol}
    (hA : ∀ u : LpForm 𝓘(ℝ, ℂ) F 0 2 vol, ∀ᵐ x ∂vol,
      A u x = vecForm b (fun i x => ∑ j, inner ℂ (b j) (u x 0) • a i j x) x)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) :
    ∃ u : (LpForm.extDeriv 𝓘(ℝ, ℂ) F 0 2 vol univ ℂ).domain,
      (∀ᵐ x ∂vol, (u : LpForm 𝓘(ℝ, ℂ) F 0 2 vol) x =
        mzeroForm 𝓘(ℝ, ℂ) (fun x => ∑ i, f i x • b i) x) ∧
      ∀ᵐ x ∂vol, (A u + LpForm.dbar F 𝔬 𝔥 u) x = vecForm b (dbarAdd a f) x := by
  classical
  obtain ⟨u, h1, h2⟩ := exists_domain_eq hg b hf
  refine ⟨u, h1, ?_⟩
  filter_upwards [h1, h2, hA u, LpForm.coeFn_add (A u) (LpForm.dbar F 𝔬 𝔥 u)] with x h3 h4 h5 h6
  rw [h6, h5, h4]
  ext v
  rw [_root_.add_apply, vecForm_apply, vecForm_apply, vecForm_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, dbarAdd, _root_.add_apply, add_comm, h3]
  congr 3
  refine Finset.sum_congr rfl fun j _ => congrArg (· • a i j x) ?_
  rw [mzeroForm_apply]
  simp [inner_sum, inner_smul_right, b.inner_eq_ite]

/-- **Solutions in `L²` are smooth.** -/
private theorem exists_smooth_of_eq [FiniteDimensional ℝ F] (hg : IsHermitianMetric M)
    (b : OrthonormalBasis ι ℂ F) (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ)
    {A : LpForm 𝓘(ℝ, ℂ) F 0 2 vol →L[ℂ] LpForm 𝓘(ℝ, ℂ) F 1 2 vol}
    (hA : ∀ u : LpForm 𝓘(ℝ, ℂ) F 0 2 vol, ∀ᵐ x ∂vol,
      A u x = vecForm b (fun i x => ∑ j, inner ℂ (b j) (u x 0) • a i j x) x)
    {β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hβ : ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (β i) univ)
    (u : (LpForm.extDeriv 𝓘(ℝ, ℂ) F 0 2 vol univ ℂ).domain)
    (hu : ∀ᵐ x ∂vol, (A u + LpForm.dbar F 𝔬 𝔥 u) x = vecForm b β x) :
    ∃ f : ι → M → ℂ, (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) ∧ dbarAdd a f = β := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := 𝓘(ℝ, ℂ)) (M := M)
  obtain ⟨f, hf, h1⟩ := exists_smooth_solution b ha hβ (LpForm.mhasWeakExtDeriv_extDeriv hμ u) (by
    filter_upwards [hu, hA u, ae_dbar_apply hg u, LpForm.coeFn_add (A u) (LpForm.dbar F 𝔬 𝔥 u)]
      with x h1 h2 h3 h4
    rw [← h3, eq_sub_of_add_eq' (h4.symm.trans h1), h2]
    ext v
    rw [_root_.sub_apply, vecForm_apply, vecForm_apply, vecForm_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    rfl)
  have hf' (i : ι) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => inner ℂ (b i) (f x) :=
    ((innerSL ℂ (b i)).restrictScalars ℝ).contDiff.contMDiff.comp hf
  refine ⟨fun i x => inner ℂ (b i) (f x), hf', ?_⟩
  obtain ⟨u', h2, h3⟩ := exists_domain_eq_dbarAdd (a := a) hg b hA hf'
  obtain rfl : u' = u := Subtype.ext (LpForm.ext (by
    filter_upwards [h1, h2] with x h4 h5
    simp only [b.sum_repr'] at h5
    rw [h4, h5]))
  funext i x
  refine ((contMDiffFormOn_dbarAdd ha hf' i).of_le (by simp)).eqOn_of_ae_eq
    ((hβ i).of_le (by simp)) hμ isOpen_univ subset_rfl ?_ x (mem_univ x)
  filter_upwards [hu, h3] with x h4 h5 _
  ext v
  rw [← inner_vecForm_apply b (dbarAdd a _) x v i, ← h5, h4, inner_vecForm_apply]

/-- **The kernel of `∂̄ + a`** in `L²` contains the smooth solutions; so these are a space of finite
dimension. -/
private theorem finiteDimensional_of_metric [FiniteDimensional ℂ F]
    (hg : IsHermitianMetric M) (b : OrthonormalBasis ι ℂ F)
    (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ) (S : Submodule ℂ (ι → M → ℂ))
    (hS : ∀ f ∈ S, (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) ∧ dbarAdd a f = 0) :
    FiniteDimensional ℂ S := by
  obtain ⟨A, hA⟩ := exists_clm_vecForm b fun i j => (ha i j).of_le (by simp : 0 ≤ ∞)
  have : FiniteDimensional ℂ ((A : LpForm 𝓘(ℝ, ℂ) F 0 2 vol →ₗ[ℂ] LpForm 𝓘(ℝ, ℂ) F 1 2 vol) +ᵥ
      LpForm.dbar F 𝔬 𝔥).ker := (hasCompactEmbedding_dbar.vadd_clm A).finiteDimensional_ker
  choose u h1 h2 using fun f : S => exists_domain_eq_dbarAdd (a := a) hg b hA (hS f f.2).1
  let L : S →ₗ[ℂ] LpForm 𝓘(ℝ, ℂ) F 0 2 vol :=
    { toFun := fun f => u f
      map_add' := fun f g => LpForm.ext (by
        filter_upwards [h1 (f + g), h1 f, h1 g, LpForm.coeFn_add (u f : LpForm 𝓘(ℝ, ℂ) F 0 2 vol)
          (u g)] with x h3 h4 h5 h6
        rw [h3, h6, h4, h5]
        ext v
        simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c f => LpForm.ext (by
        filter_upwards [h1 (c • f), h1 f, LpForm.coeFn_smul c (u f : LpForm 𝓘(ℝ, ℂ) F 0 2 vol)]
          with x h3 h4 h5
        rw [h3, RingHom.id_apply, h5, h4]
        ext v
        simp [mul_smul, Finset.smul_sum]) }
  have hL (f : S) : L f ∈ ((A : LpForm 𝓘(ℝ, ℂ) F 0 2 vol →ₗ[ℂ] LpForm 𝓘(ℝ, ℂ) F 1 2 vol) +ᵥ
      LpForm.dbar F 𝔬 𝔥).ker := by
    refine LinearPMap.mem_ker_iff.2 ⟨u f, rfl, LpForm.ext ?_⟩
    filter_upwards [h2 f, LpForm.coeFn_zero (I := 𝓘(ℝ, ℂ)) (F := F) (n := 1) (p := 2) (μ := vol)]
      with x h3 h4
    refine h3.trans ?_
    rw [h4, (hS f f.2).2]
    ext v
    rw [vecForm_apply]
    simp
  refine FiniteDimensional.of_injective (L.codRestrict _ hL) fun f g hfg => Subtype.ext ?_
  have h3 : L f = L g := congrArg (fun y => (y.1 : LpForm 𝓘(ℝ, ℂ) F 0 2 vol)) hfg
  classical
  funext i
  refine (((hS f f.2).1 i).continuous.ae_eq_iff_eq vol ((hS g g.2).1 i).continuous).1 ?_
  filter_upwards [h1 f, h1 g] with x h4 h5
  have h6 := congrArg (inner ℂ (b i)) (DFunLike.congr_fun ((h4.symm.trans
    (congrArg (fun y : LpForm 𝓘(ℝ, ℂ) F 0 2 vol => y x) h3)).trans h5) 0)
  simpa [mzeroForm_apply, inner_sum, inner_smul_right, b.inner_eq_ite] using h6

omit [CompleteSpace F] in
/-- The inner product of a form `η` in `L²` with a vector-valued form of type `(0,1)`. -/
private theorem inner_eq_sum_integral (hg : IsHermitianMetric M) (b : OrthonormalBasis ι ℂ F)
    (η : LpForm 𝓘(ℝ, ℂ) F 1 2 vol)
    {ψ : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hψ : ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (ψ i) univ) (hψ' : ∀ i, IsZeroOne (ψ i))
    {B : LpForm 𝓘(ℝ, ℂ) F 1 2 vol} (hB : ∀ᵐ x ∂vol, B x = vecForm b ψ x) :
    inner ℂ η B = -Complex.I * ∑ i, integral (wedge (ψ i) (holPart (conjForm fun x =>
      ((innerSL ℂ (b i)).restrictScalars ℝ).compContinuousAlternatingMap (η x)))) := by
  rw [LpForm.inner_def, Finset.mul_sum]
  refine (integral_congr_ae (g := fun x => ∑ i, formInner ℂ (((innerSL ℂ (b i)).restrictScalars
    ℝ).compContinuousAlternatingMap (η x)) (ψ i x)) (hB.mono fun x hx => ?_)).trans ?_
  · dsimp only
    rw [hx, formInner_vecForm]
  · rw [integral_finsetSum _ fun i _ => (η.memLpForm.clm_comp _).integrable_formInner ℂ
      (((hψ i).of_le (by simp : 0 ≤ ∞)).memLpForm_of_compactSpace (μ := vol) 2)]
    exact Finset.sum_congr rfl fun i _ => integral_formInner_eq hg _ (hψ' i)

omit [T2Space M] [CompactSpace M] in
private theorem memLpForm_holPart (hg : IsHermitianMetric M)
    {α : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} (h : MemLpForm 𝓘(ℝ, ℂ) α 2 vol) :
    MemLpForm 𝓘(ℝ, ℂ) (holPart α) 2 vol := by
  have h1 := (h.sub ((h.formStar 𝔬 (by simp) 𝔥).const_smul (-Complex.I))).const_smul (2⁻¹ : ℂ)
  convert h1 using 2 with x
  rw [holPart, formStar_eq_neg_comp hg, neg_smul_neg]

omit [T2Space M] [CompactSpace M] [CompleteSpace F] in
private theorem memLpForm_vecForm (b : OrthonormalBasis ι ℂ F)
    {w : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (h : ∀ i, MemLpForm 𝓘(ℝ, ℂ) (w i) 2 vol) : MemLpForm 𝓘(ℝ, ℂ) (vecForm b w) 2 vol := by
  classical
  have key (s : Finset ι) : MemLpForm 𝓘(ℝ, ℂ) (fun x => ∑ i ∈ s,
      ((ContinuousLinearMap.toSpanSingleton ℂ (b i)).restrictScalars
        ℝ).compContinuousAlternatingMap (w i x)) 2 vol := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using MemLpForm.zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((h i).clm_comp _).add ih
  exact key Finset.univ

private theorem integral_wedge_congr
    {ψ w s : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} (h : ∀ᵐ x ∂vol, w x = s x) :
    integral (wedge ψ w) = integral (wedge ψ s) := by
  rw [integral_eq, integral_eq]
  refine integral_congr_ae (h.mono fun x hx => ?_)
  have h1 : wedge ψ w x = wedge ψ s x := by
    ext v
    rw [wedge_apply, wedge_apply, hx]
  change hodgeStar _ _ (wedge ψ w x) 0 = hodgeStar _ _ (wedge ψ s x) 0
  rw [h1]

end operator

/-! ### Stokes' theorem -/

section stokes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  [CompactSpace M] [T2Space M] {ι : Type*} [Fintype ι]

/-- **Integration by parts** for `∂̄ + a`. -/
private theorem sum_integral_wedge_dbarAdd
    {a : ι → ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} {f : ι → M → ℂ}
    (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i))
    {w : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hw : ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (w i) univ) (hw' : ∀ i, IsOneZero (w i)) :
    ∑ i, integral (wedge (dbarAdd a f i) (w i)) = -∑ j, integral fun x =>
      f j x • (mextDeriv 𝓘(ℝ, ℂ) (w j) x - ∑ i, wedge (a i j) (w i) x) := by
  have h1 (j : ι) : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (fun x => mextDeriv 𝓘(ℝ, ℂ) (w j) x -
      ∑ i, wedge (a i j) (w i) x) univ :=
    ((hw j).mextDeriv isOpen_univ (by simp)).sub
      (ContMDiffFormOn.finset_sum _ fun i _ => (ha i j).wedge (hw i))
  have h2 (j : ι) := (h1 j).smul_complex le_rfl (hf j).contMDiffOn
  have h3 (i : ι) := (contMDiffFormOn_dbarAdd ha hf i).wedge (hw i)
  have h4 (j : ι) := (hw j).smul_complex le_rfl (hf j).contMDiffOn
  have h0 : (0 : WithTop ℕ∞) ≤ ∞ := by simp
  rw [eq_neg_iff_add_eq_zero, ← integral_sum _ fun i _ => (h3 i).of_le h0,
    ← integral_sum _ fun j _ => (h2 j).of_le h0,
    ← integral_add (ContMDiffFormOn.finset_sum _ fun i _ => (h3 i).of_le h0)
      (ContMDiffFormOn.finset_sum _ fun j _ => (h2 j).of_le h0)]
  refine Eq.trans ?_ ((integral_sum Finset.univ fun j _ => ((h4 j).mextDeriv isOpen_univ
    (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞))).trans (Finset.sum_eq_zero fun j _ =>
      integral_mextDeriv ((h4 j).of_le (by simp))))
  congr 1
  funext x
  have h5 (j : ι) : mextDeriv 𝓘(ℝ, ℂ) (fun x => f j x • w j x) x =
      wedge (dbar (f j)) (w j) x + f j x • mextDeriv 𝓘(ℝ, ℂ) (w j) x := by
    rw [mextDeriv_smul_complex ((hf j).mdifferentiable (by simp) x)
      ((hw j).mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x)), wedge_mvfderiv (hw' j)]
  have h6 (i : ι) : wedge (dbarAdd a f i) (w i) x =
      wedge (dbar (f i)) (w i) x + ∑ j, f j x • wedge (a i j) (w i) x := by
    ext v
    simp only [dbarAdd, wedge_apply, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_assoc]
    ring
  simp only [h5, h6, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun i j => f j x • wedge (a i j) (w i) x)]
  abel

/-- The adjoint equation holds in the strong sense, if it holds in the weak sense. -/
private theorem mextDeriv_eq_of_forall
    {a : ι → ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ)
    {w : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hw : ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (w i) univ) (hw' : ∀ i, IsOneZero (w i))
    (h : ∀ f : ι → M → ℂ, (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) →
      ∑ i, integral (wedge (dbarAdd a f i) (w i)) = 0) (j : ι) (x : M) :
    mextDeriv 𝓘(ℝ, ℂ) (w j) x = ∑ i, wedge (a i j) (w i) x := by
  classical
  rw [← sub_eq_zero]
  refine congrFun (eq_zero_of_forall_integral_smul (η := fun x => mextDeriv 𝓘(ℝ, ℂ) (w j) x -
    ∑ i, wedge (a i j) (w i) x) ?_ fun g hg => ?_) x
  · exact (((hw j).mextDeriv isOpen_univ (by simp : ∞ + 1 ≤ ∞)).sub
      (ContMDiffFormOn.finset_sum _ fun i _ => (ha i j).wedge (hw i))).of_le (by simp)
  · let f : ι → M → ℂ := fun i => if i = j then fun x => (g x : ℂ) else fun _ => 0
    have hf (i : ι) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i) := by
      by_cases hij : i = j
      · have h1 : f i = fun x => (g x : ℂ) := ite_eq_left hij
        rw [h1]
        exact Complex.ofRealCLM.contDiff.contMDiff.comp hg
      · simpa [f, hij] using contMDiff_const
    have h1 := h f hf
    rw [sum_integral_wedge_dbarAdd ha hf hw hw', neg_eq_zero, Finset.sum_eq_single j] at h1
    · simpa [f] using h1
    · intro i _ hij
      have h2 := integral_smul (M := M) 0 fun _ => 0
      simpa [f, hij] using h2
    · simp

end stokes

/-! ### The two theorems -/

/-- A closed operator with compact embedding plus a bounded operator: `B` is in the range if it is
orthogonal to every vector that is orthogonal to the range. -/
private theorem exists_of_forall_orthogonal {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : H →ₗ.[ℂ] K} (h1 : T.HasCompactEmbedding) (h2 : T.IsClosed)
    (A : H →L[ℂ] K) {B : K}
    (h : ∀ η : K, (∀ u : T.domain, inner ℂ η (A u + T u) = 0) → inner ℂ η B = 0) :
    ∃ u : T.domain, A u + T u = B := by
  let R : Submodule ℂ K := ((A : H →ₗ[ℂ] K) +ᵥ T).toFun.range
  have hcl : IsClosed (R : Set K) := (h1.vadd_clm A).isClosed_range (h2.vadd_clm A)
  have : CompleteSpace R := hcl.completeSpace_coe
  have hB : B ∈ Rᗮᗮ := (Submodule.mem_orthogonal _ _).2 fun η hη =>
    h η fun u => (Submodule.mem_orthogonal' _ _).1 hη _ ⟨u, rfl⟩
  rw [Submodule.orthogonal_orthogonal] at hB
  exact hB

section main

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  [CompactSpace M] [T2Space M] {ι : Type*} [Fintype ι]
  {a : ι → ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
  {β : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F]

local notation "vol" => riemannianVolume 𝓘(ℝ, ℂ) M

local notation "𝔬" => ManifoldOrientation.isOrientationOn (complexOrientation M)

local notation "𝔥" => (Complex.finrank_real_complex.symm : 1 + 1 = finrank ℝ ℂ)

/-- A form in `L²` that is orthogonal to the range of `∂̄ + a` is orthogonal to every `β` that
satisfies the condition of the theorem. -/
private theorem inner_eq_zero_of_metric [FiniteDimensional ℝ F] (hg : IsHermitianMetric M)
    (b : OrthonormalBasis ι ℂ F) (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ)
    (ha' : ∀ i j, IsZeroOne (a i j)) (hβ : ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (β i) univ)
    (hβ' : ∀ i, IsZeroOne (β i))
    (h : ∀ w : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ,
      (∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (w i) univ) → (∀ i, IsOneZero (w i)) →
        (∀ j x, mextDeriv 𝓘(ℝ, ℂ) (w j) x = ∑ i, wedge (a i j) (w i) x) →
          ∑ i, integral (wedge (β i) (w i)) = 0)
    {A : LpForm 𝓘(ℝ, ℂ) F 0 2 vol →L[ℂ] LpForm 𝓘(ℝ, ℂ) F 1 2 vol}
    (hA : ∀ u : LpForm 𝓘(ℝ, ℂ) F 0 2 vol, ∀ᵐ x ∂vol,
      A u x = vecForm b (fun i x => ∑ j, inner ℂ (b j) (u x 0) • a i j x) x)
    {η : LpForm 𝓘(ℝ, ℂ) F 1 2 vol}
    (hη : ∀ u : (LpForm.extDeriv 𝓘(ℝ, ℂ) F 0 2 vol univ ℂ).domain,
      inner ℂ η (A u + LpForm.dbar F 𝔬 𝔥 u) = 0)
    {B : LpForm 𝓘(ℝ, ℂ) F 1 2 vol} (hB : ∀ᵐ x ∂vol, B x = vecForm b β x) : inner ℂ η B = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := 𝓘(ℝ, ℂ)) (M := M)
  have h0 : (0 : WithTop ℕ∞) ≤ ∞ := by simp
  rw [inner_eq_sum_integral hg b η hβ hβ' hB]
  set w : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ := fun i =>
    holPart (conjForm fun x => ((innerSL ℂ (b i)).restrictScalars
      ℝ).compContinuousAlternatingMap (η x))
  have h1 (f : ι → M → ℂ) (hf : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) :
      ∑ i, integral (wedge (dbarAdd a f i) (w i)) = 0 := by
    obtain ⟨u, -, hu⟩ := exists_domain_eq_dbarAdd (a := a) hg b hA hf
    have h2 := inner_eq_sum_integral hg b η (contMDiffFormOn_dbarAdd ha hf)
      (isZeroOne_dbarAdd ha') hu
    rw [hη u] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (by simp)
  obtain ⟨s, hs, hws⟩ := exists_smooth_adjoint (w := w) b ha ha' (fun i => isOneZero_holPart _)
    (memLpForm_vecForm b fun i => memLpForm_holPart hg ((η.memLpForm.clm_comp _).clm_comp _)) h1
  have hs' (i : ι) : IsOneZero (s i) := by
    have h2 : s i = holPart (s i) := by
      funext x
      refine ((hs i).of_le h0).eqOn_of_ae_eq ((contMDiffFormOn_holPart le_rfl (hs i)).of_le h0)
        hμ isOpen_univ subset_rfl ((hws i).mono fun x hx _ => ?_) x (mem_univ x)
      have h3 : holPart (s i) x = holPart (w i) x := by rw [holPart, holPart, hx]
      rw [h3, holPart_eq_self (isOneZero_holPart _)]
      exact hx.symm
    rw [h2]
    exact isOneZero_holPart _
  have h2 (ψ : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) :
      ∑ i, integral (wedge (ψ i) (w i)) = ∑ i, integral (wedge (ψ i) (s i)) :=
    Finset.sum_congr rfl fun i _ => integral_wedge_congr (hws i)
  rw [h2, h s hs hs' (mextDeriv_eq_of_forall ha hs hs' fun f hf => (h2 _).symm.trans (h1 f hf)),
    mul_zero]

private theorem exists_of_metric [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]
    (hg : IsHermitianMetric M) (b : OrthonormalBasis ι ℂ F)
    (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ)
    (ha' : ∀ i j, IsZeroOne (a i j)) (hβ : ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (β i) univ)
    (hβ' : ∀ i, IsZeroOne (β i))
    (h : ∀ w : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ,
      (∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (w i) univ) → (∀ i, IsOneZero (w i)) →
        (∀ j x, mextDeriv 𝓘(ℝ, ℂ) (w j) x = ∑ i, wedge (a i j) (w i) x) →
          ∑ i, integral (wedge (β i) (w i)) = 0) :
    ∃ f : ι → M → ℂ, (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) ∧ dbarAdd a f = β := by
  have h0 : (0 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨A, hA⟩ := exists_clm_vecForm b fun i j => (ha i j).of_le h0
  have hB2 := ((contMDiffFormOn_vecForm b hβ).of_le h0).memLpForm_of_compactSpace (μ := vol) 2
  obtain ⟨u, hu'⟩ := exists_of_forall_orthogonal (T := LpForm.dbar F 𝔬 𝔥)
    hasCompactEmbedding_dbar (LpForm.isClosed_dbar hasSmallCutoffs_of_compactSpace) A
    (B := hB2.toLp) fun η hη => inner_eq_zero_of_metric hg b ha ha' hβ hβ' h hA hη
      (LpForm.coeFn_toLp hB2)
  refine exists_smooth_of_eq hg b ha hA hβ u ?_
  rw [hu']
  exact LpForm.coeFn_toLp hB2

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] in
/-- **The range of `∂̄ + a`.** Let `M` be a compact Riemann surface and let `a` be a matrix of
smooth forms of type `(0,1)`. The equation `(∂̄ + a) f = β` for a family `β` of smooth forms of type
`(0,1)` has a smooth solution `f` if and only if `∑ᵢ ∫ βᵢ ∧ wᵢ = 0` for all solutions `w` of the
adjoint equation: families of smooth forms of type `(1,0)` with `dwⱼ = ∑ᵢ aᵢⱼ ∧ wᵢ`. -/
theorem exists_dbarAdd_eq_iff (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ)
    (ha' : ∀ i j, IsZeroOne (a i j)) (hβ : ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (β i) univ)
    (hβ' : ∀ i, IsZeroOne (β i)) :
    (∃ f : ι → M → ℂ, (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) ∧ dbarAdd a f = β) ↔
      ∀ w : ι → ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ,
        (∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (w i) univ) → (∀ i, IsOneZero (w i)) →
          (∀ j x, mextDeriv 𝓘(ℝ, ℂ) (w j) x = ∑ i, wedge (a i j) (w i) x) →
            ∑ i, integral (wedge (β i) (w i)) = 0 := by
  constructor
  · rintro ⟨f, hf, rfl⟩ w hw hw' hdw
    rw [sum_integral_wedge_dbarAdd ha hf hw hw', neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 := integral_smul (M := M) 0 fun _ => 0
    simpa [hdw] using h1
  · intro h
    obtain ⟨g, hg⟩ := exists_isHermitianMetric M
    let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
    have := hg.1.isContinuousRiemannianBundle
    have := secondCountableTopology M
    borelize M
    exact exists_of_metric hg.2 (EuclideanSpace.basisFun ι ℂ) ha ha' hβ hβ' h

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] in
/-- **The kernel of `∂̄ + a` has finite dimension** on a compact Riemann surface: every space of
smooth solutions of `(∂̄ + a) f = 0` has finite dimension. Here the forms `aᵢⱼ` need not be of type
`(0,1)`. -/
theorem finiteDimensional_ker_dbarAdd (ha : ∀ i j, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (a i j) univ)
    (S : Submodule ℂ (ι → M → ℂ))
    (hS : ∀ f ∈ S, (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i)) ∧ dbarAdd a f = 0) :
    FiniteDimensional ℂ S := by
  obtain ⟨g, hg⟩ := exists_isHermitianMetric M
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
  have := hg.1.isContinuousRiemannianBundle
  have := secondCountableTopology M
  borelize M
  exact finiteDimensional_of_metric hg.2 (EuclideanSpace.basisFun ι ℂ) ha S hS

end main

end RiemannSurface
