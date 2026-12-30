/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.DiracLaplacian
import Geomlib.Operators.FirstOrderDirichlet
import Geomlib.Operators.FormSpectrum
import Geomlib.Operators.FriedrichsExtension

/-!
# The Laplace operator in an open set, with the condition of Dirichlet

Let `U` be an open set in a Euclidean space `E`. The operator `-Δ` on the smooth functions with
compact support in `U` is semibounded in `L²(U)`. Its Friedrichs extension is `T† T`, where `T` is
the closure of the gradient on these functions (`FirstOrder.dirichletOp`): this is the operator
`-Δ` with the condition of Dirichlet.

* If `U` lies between two parallel hyperplanes with the distance `2 R`, then
  `‖u‖ ≤ 2 R ‖∇ u‖` (the inequality of Poincaré). So the spectrum is bounded from below by a
  positive number.
* If `U` is bounded, then there is a Hilbert basis of eigenvectors, and the eigenvalues are positive
  and tend to infinity. There is no condition on the boundary of `U`.

## Main definitions

* `testLaplacian 𝕜 F U ν`: the operator `-Δ` on the test functions in `U`.

## Main statements

* `FirstOrder.hasCompactEmbedding_dirichletOp_grad`: Rellich's theorem for the gradient.
* `FirstOrder.norm_le_dirichletOp_grad`: the inequality of Poincaré.
* `FirstOrder.exists_memH1_extendZero`: the extension by zero is in `H¹(E)`.
* `isSemibounded_testLaplacian`, `friedrichs_testLaplacian`: the Friedrichs extension.
* `exists_hilbertBasis_friedrichs_testLaplacian`: the eigenvectors.

## References

* M. Reed, B. Simon, *Methods of modern mathematical physics IV*, Section XIII.15.
* L. C. Evans, *Partial differential equations*, Sections 5.6 and 6.5.
-/

open MeasureTheory Set Filter Metric Laplacian
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace LinearPMap
open ContinuousLinearMap (adjoint)

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [Fintype ι] (b : OrthonormalBasis ι ℝ E)

namespace FirstOrder

/-! ### The gradient and the Laplace operator -/

theorem grad_apply_apply (φ : E → F) (x : E) (i : ι) :
    (grad 𝕜 F b).apply φ x i = fderiv ℝ φ x (b i) := by
  rw [apply_apply, grad_potential, zero_apply, add_zero, grad_symbol_apply]

theorem contDiff_grad_apply {φ : E → F} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ ((grad 𝕜 F b).apply φ) :=
  contDiff_apply_of_potential_eq_zero rfl hφ

variable [CompleteSpace F] [FiniteDimensional ℝ E]

/-- The formal adjoint of the gradient is the negative divergence. -/
theorem grad_formalAdjoint_symbol (S : E →L[ℝ] PiLp 2 fun _ : ι => F) :
    (grad 𝕜 F b).formalAdjoint.symbol S = -∑ i, S (b i) i := by
  classical
  rw [formalAdjoint_symbol_apply _ b.toBasis]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ext_inner_left 𝕜 fun v => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, b.coe_toBasis,
    Finset.sum_eq_single i]
  · simp [symbolAt_apply, b.repr_self]
  · intro j _ hj
    simp [symbolAt_apply, b.repr_self, hj]
  · simp

/-- **The operator `D† D` for the gradient is `-Δ`**, a case of
`FirstOrder.IsDiracType.formalAdjoint_apply_apply`. -/
theorem grad_formalAdjoint_apply_grad {φ : E → F} (hφ : ContDiff ℝ 2 φ) :
    (grad 𝕜 F b).formalAdjoint.apply ((grad 𝕜 F b).apply φ) = -Δ φ := by
  rw [(isDiracType_grad b).formalAdjoint_apply_apply rfl hφ, RCLike.ofReal_one, one_smul]

/-! ### The inequality of Poincaré -/

variable [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [μ.IsAddHaarMeasure] {U : Set E}

omit [FiniteDimensional ℝ E] in
/-- The square of the norm, by a partial integration in the direction of the unit vector `e`. -/
theorem integral_inner_self_add_eq_zero [FiniteDimensional ℝ E] {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {e : E} (he : ‖e‖ = 1) (c : ℝ) :
    ∫ x, (⟪φ x, φ x + (⟪e, x⟫_ℝ - c) • fderiv ℝ φ x e⟫_𝕜 +
      ⟪fderiv ℝ φ x e, (⟪e, x⟫_ℝ - c) • φ x⟫_𝕜) ∂μ = 0 := by
  have hX : ContDiff ℝ 1 fun x : E => ⟪e, x⟫_ℝ - c := (contDiff_const.inner ℝ contDiff_id).sub
    contDiff_const
  have hψ : ContDiff ℝ 1 fun x => (⟪e, x⟫_ℝ - c) • φ x := hX.smul hφ
  have hψc : HasCompactSupport fun x => (⟪e, x⟫_ℝ - c) • φ x := hφc.smul_left
  have hd (x : E) : fderiv ℝ (fun x => (⟪e, x⟫_ℝ - c) • φ x) x e =
      φ x + (⟪e, x⟫_ℝ - c) • fderiv ℝ φ x e := by
    have h1 : HasFDerivAt (fun x : E => ⟪e, x⟫_ℝ - c) (innerSL ℝ e) x :=
      (innerSL ℝ e).hasFDerivAt.sub_const c
    rw [(h1.fun_smul (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp [he, add_comm]
  have hφ' : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 := (HasWeakFDeriv.of_contDiff (μ := μ) hφ).integral_bilin_fderiv (innerBilin 𝕜 F) hψ hψc
    (subset_univ _) e
  simp only [innerBilin_apply, hd] at h1
  rw [integral_add, h1, neg_add_cancel]
  · refine Continuous.integrable_of_hasCompactSupport ?_ (hφc.mono fun x hx h => hx ?_)
    · exact hφ.continuous.inner (hφ.continuous.add (hX.continuous.smul hφ'))
    · simp [h]
  · refine Continuous.integrable_of_hasCompactSupport ?_ (hφc.mono fun x hx h => hx ?_)
    · exact hφ'.inner (hX.continuous.smul hφ.continuous)
    · simp [h]

variable (𝕜) in
include 𝕜 in
/-- The inequality of Poincaré for a function of class `C¹` with compact support between two
parallel hyperplanes, in the direction of a unit vector `e`. -/
theorem integral_norm_sq_le_of_abs_inner_sub_le {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {e : E} (he : ‖e‖ = 1) {c R : ℝ}
    (hR : ∀ x ∈ tsupport φ, |⟪e, x⟫_ℝ - c| ≤ R) :
    ∫ x, ‖φ x‖ ^ 2 ∂μ ≤ 2 * R * ∫ x, ‖φ x‖ * ‖fderiv ℝ φ x e‖ ∂μ := by
  have hφ' : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hX : Continuous fun x : E => ⟪e, x⟫_ℝ - c := by fun_prop
  set f : E → 𝕜 := fun x => ⟪φ x, (⟪e, x⟫_ℝ - c) • fderiv ℝ φ x e⟫_𝕜 +
    ⟪fderiv ℝ φ x e, (⟪e, x⟫_ℝ - c) • φ x⟫_𝕜 with hf
  have h1 : ∫ x, ((‖φ x‖ ^ 2 : ℝ) : 𝕜) ∂μ = -∫ x, f x ∂μ := by
    rw [eq_neg_iff_add_eq_zero, ← integral_inner_self_add_eq_zero (𝕜 := 𝕜) (μ := μ) hφ hφc he c,
      ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf, inner_add_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow, add_assoc]
    · refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (hφc.mono fun x hx h => hx ?_)
      simp [h]
    · refine Continuous.integrable_of_hasCompactSupport ?_ (hφc.mono fun x hx h => hx ?_)
      · exact (hφ.continuous.inner (hX.smul hφ')).add (hφ'.inner (hX.smul hφ.continuous))
      · simp [hf, h]
  have h2 : ∫ x, ‖φ x‖ ^ 2 ∂μ = ‖∫ x, f x ∂μ‖ := by
    rw [← norm_neg, ← h1, integral_ofReal, RCLike.norm_ofReal, abs_of_nonneg]
    exact integral_nonneg fun x => by positivity
  rw [h2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun x => ?_)
  · refine Continuous.integrable_of_hasCompactSupport ?_ (hφc.mono fun x hx h => hx ?_)
    · exact continuous_const.mul (hφ.continuous.norm.mul hφ'.norm)
    · simp [h]
  · by_cases hx : x ∈ tsupport φ
    · have h3 : ‖(⟪e, x⟫_ℝ - c) • fderiv ℝ φ x e‖ ≤ R * ‖fderiv ℝ φ x e‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact hR x hx
      have h4 : ‖(⟪e, x⟫_ℝ - c) • φ x‖ ≤ R * ‖φ x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact hR x hx
      calc ‖f x‖ ≤ ‖φ x‖ * (R * ‖fderiv ℝ φ x e‖) + ‖fderiv ℝ φ x e‖ * (R * ‖φ x‖) :=
            (norm_add_le _ _).trans (add_le_add
              ((norm_inner_le_norm _ _).trans (by gcongr))
              ((norm_inner_le_norm _ _).trans (by gcongr)))
        _ = _ := by ring
    · simp [hf, image_eq_zero_of_notMem_tsupport hx]

/-- **The inequality of Poincaré** with the condition of Dirichlet, for an open set between two
parallel hyperplanes with the distance `2 R`. -/
theorem norm_le_dirichletOp_grad (hU : IsOpen U) (hν : ν = μ.restrict U) (i : ι) {c R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ x ∈ U, |⟪b i, x⟫_ℝ - c| ≤ R)
    (u : ((grad 𝕜 F b).dirichletOp U ν).domain) :
    ‖(u : Lp F 2 ν)‖ ≤ 2 * R * ‖(grad 𝕜 F b).dirichletOp U ν u‖ := by
  refine norm_le_dirichletOp (isLocallyBounded_grad b μ) hU hν (fun φ hφ hφc hφU u w h1 h2 => ?_) u
  have h0 (x : E) (hx : x ∉ U) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hφU h)
  have h3 := integral_norm_sq_le_of_abs_inner_sub_le 𝕜 (μ := μ) (hφ.of_le (by simp)) hφc
    (b.orthonormal.1 i) fun x hx => hR x (hφU hx)
  have h4 : ∫ x, ‖φ x‖ ^ 2 ∂μ = ‖u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq, integral_congr_ae (h1.mono fun x hx => by rw [hx]), hν,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [h0 x hx]]
  have h5 : ∫ x, ‖φ x‖ * ‖fderiv ℝ φ x (b i)‖ ∂μ ≤ ‖u‖ * ‖w‖ := by
    have h6 : ∫ x, ‖φ x‖ * ‖fderiv ℝ φ x (b i)‖ ∂μ = ∫ x, ‖φ x‖ * ‖fderiv ℝ φ x (b i)‖ ∂ν := by
      rw [hν, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [h0 x hx]]
    rw [h6]
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      ((Lp.memLp u).norm.integrable_mul (Lp.memLp w).norm) ?_)
      (((Lp.memLp u).integral_norm_mul_norm_le (Lp.memLp w)).trans_eq (by
        rw [← Lp.norm_def, ← Lp.norm_def]))
    filter_upwards [h1, h2] with x hx hx'
    simp only [Pi.mul_apply]
    rw [hx, hx', ← grad_apply_apply (𝕜 := 𝕜) b]
    gcongr
    exact PiLp.norm_apply_le _ i
  rw [h4] at h3
  have h6 : ‖u‖ * ‖u‖ ≤ ‖u‖ * (2 * R * ‖w‖) := by nlinarith [mul_le_mul_of_nonneg_left h5 hR0]
  rcases (norm_nonneg u).eq_or_lt with h7 | h7
  · rw [← h7]
    positivity
  · exact le_of_mul_le_mul_left h6 h7

/-- The extension by zero maps the domain of the closed gradient with the condition of Dirichlet to
the space `H¹(E)`. -/
theorem exists_memH1_extendZero (hU : IsOpen U) {u : Lp F 2 (μ.restrict U)}
    (hu : u ∈ ((grad 𝕜 F b).dirichletOp U (μ.restrict U)).domain) :
    ∃ u', MemH1 (Lp.extendZero 𝕜 hU.measurableSet u) u' μ := by
  have h := extendZero_mem_graph_closedOp (isLocallyBounded_grad b μ) hU
    (((grad 𝕜 F b).dirichletOp U (μ.restrict U)).mem_graph ⟨u, hu⟩)
  exact (mem_domain_closedOp_grad_iff b).1 (LinearPMap.mem_domain_of_mem_graph h)

/-- **Rellich's theorem for bounded open sets.** The space `H¹₀(U)`, the domain of the closed
gradient with the condition of Dirichlet, is compactly embedded in `L²(U)`. -/
theorem hasCompactEmbedding_dirichletOp_grad [FiniteDimensional 𝕜 F] (hU : IsOpen U)
    (hν : ν = μ.restrict U) (hb : Bornology.IsBounded U) :
    ((grad 𝕜 F b).dirichletOp U ν).HasCompactEmbedding :=
  (isDiracType_grad b).isElliptic.hasCompactEmbedding_dirichletOp (isLocallyBounded_grad b μ) hU hν
    hb

end FirstOrder

/-! ### The Laplace operator on test functions -/

open FirstOrder

section laplacian

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

variable (𝕜 F) in
/-- The pairs of classes `(φ, -Δ φ)` in `L²(ν)`, for smooth functions `φ` with compact support in
`U`. -/
def testLaplacianGraph (U : Set E) (ν : Measure E) : Submodule 𝕜 (Lp F 2 ν × Lp F 2 ν) where
  carrier := {p | ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
    p.1 =ᵐ[ν] φ ∧ p.2 =ᵐ[ν] -Δ φ}
  add_mem' := by
    rintro p q ⟨φ, hφ, hφc, hφU, h1, h2⟩ ⟨ψ, hψ, hψc, hψU, h3, h4⟩
    refine ⟨φ + ψ, hφ.add hψ, hφc.add hψc, (tsupport_add φ ψ).trans (union_subset hφU hψU),
      (Lp.coeFn_add _ _).trans (h1.add h3), (Lp.coeFn_add _ _).trans ((h2.add h4).trans ?_)⟩
    refine EventuallyEq.of_eq (funext fun x => ?_)
    have h5 := ((hφ.of_le (by simp)).contDiffAt (x := x)).laplacian_add
      ((hψ.of_le (by simp)).contDiffAt (x := x))
    simp only [Pi.add_apply, Pi.neg_apply, h5, neg_add]
  zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, by simp [tsupport],
    Lp.coeFn_zero _ _ _, by
      have h : Δ (0 : E → F) = 0 := InnerProductSpace.laplacian_const (c := (0 : F))
      rw [h, neg_zero]
      exact Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c p ⟨φ, hφ, hφc, hφU, h1, h2⟩
    refine ⟨c • φ, hφ.const_smul c, hφc.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) φ).trans hφU,
      (Lp.coeFn_smul _ _).trans (h1.const_smul c),
      (Lp.coeFn_smul _ _).trans ((h2.const_smul c).trans ?_)⟩
    refine EventuallyEq.of_eq (funext fun x => ?_)
    have h5 := InnerProductSpace.laplacian_smul c ((hφ.of_le (by simp)).contDiffAt (x := x))
    simp only [Pi.smul_apply, Pi.neg_apply, h5, smul_neg]

variable (𝕜 F) in
/-- **The operator `-Δ`** in `L²(ν)` on the smooth functions with compact support in `U`. Here `ν`
is the restriction to `U` of a Haar measure. -/
noncomputable def testLaplacian (U : Set E) (ν : Measure E) : Lp F 2 ν →ₗ.[𝕜] Lp F 2 ν :=
  (testLaplacianGraph 𝕜 F U ν).toLinearPMap

variable [CompleteSpace F] [BorelSpace E] {μ ν : Measure E} [μ.IsAddHaarMeasure] {U : Set E}

/-- `(φ, -Δ φ)` is in the graph of `T† T`, where `T` is the closed gradient with the condition of
Dirichlet. -/
theorem testLaplacianGraph_le (hU : IsOpen U) (hν : ν = μ.restrict U) :
    testLaplacianGraph 𝕜 F U ν ≤ ((grad 𝕜 F b).dirichletOp U ν).adjointCompSelf.graph := by
  rintro ⟨u, w⟩ ⟨φ, hφ, hφc, hφU, h1, h2⟩
  refine mem_graph_adjointCompSelf_dirichletOp (isLocallyBounded_grad b μ) hU hν hφ hφc hφU
    (contDiff_grad_apply b hφ) h1 ?_
  rwa [grad_formalAdjoint_apply_grad b (hφ.of_le (by simp))]

theorem mem_graph_testLaplacian_iff (hU : IsOpen U) (hν : ν = μ.restrict U) {u w : Lp F 2 ν} :
    (u, w) ∈ (testLaplacian 𝕜 F U ν).graph ↔ ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ U ∧ u =ᵐ[ν] φ ∧ w =ᵐ[ν] -Δ φ := by
  rw [testLaplacian, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨u, w⟩ h (rfl : u = 0)
    exact LinearPMap.graph_fst_eq_zero_snd _
      (testLaplacianGraph_le (stdOrthonormalBasis ℝ E) hU hν h) rfl

/-- `-Δ` on the test functions is a restriction of `T† T`. -/
theorem testLaplacian_le (hU : IsOpen U) (hν : ν = μ.restrict U) :
    testLaplacian 𝕜 F U ν ≤ ((grad 𝕜 F b).dirichletOp U ν).adjointCompSelf := by
  refine LinearPMap.le_of_le_graph fun p hp => ?_
  exact testLaplacianGraph_le b hU hν ((mem_graph_testLaplacian_iff hU hν).1 hp)

theorem domain_testLaplacian (hU : IsOpen U) (hν : ν = μ.restrict U) :
    (testLaplacian 𝕜 F U ν).domain = ((grad 𝕜 F b).testOpOn U ν).domain := by
  ext u
  rw [(isLocallyBounded_grad (𝕜 := 𝕜) (F := F) b μ).mem_domain_testOpOn_iff hU hν]
  constructor
  · intro h
    obtain ⟨φ, hφ, hφc, hφU, h1, -⟩ :=
      (mem_graph_testLaplacian_iff hU hν).1 (LinearPMap.mem_graph _ ⟨u, h⟩)
    exact ⟨φ, hφ, hφc, hφU, h1⟩
  · rintro ⟨φ, hφ, hφc, hφU, h1⟩
    have h2 : MemLp (-Δ φ) 2 ν := by
      rw [← grad_formalAdjoint_apply_grad (𝕜 := 𝕜) b (hφ.of_le (by simp)), hν]
      exact ((isLocallyBounded_grad (𝕜 := 𝕜) b μ).formalAdjoint.memLp_apply
        ((contDiff_grad_apply b hφ).of_le (by simp)) (hφc.of_isClosed_subset
          (isClosed_tsupport _) (tsupport_apply_subset φ)) 2).restrict U
    exact LinearPMap.mem_domain_of_mem_graph ((mem_graph_testLaplacian_iff hU hν).2
      ⟨φ, hφ, hφc, hφU, h1, h2.coeFn_toLp⟩)

/-- The operator `-Δ` on the test functions in `U` is symmetric, and `0` is a lower bound. -/
theorem isSemibounded_testLaplacian (hU : IsOpen U) (hν : ν = μ.restrict U) :
    (testLaplacian 𝕜 F U ν).IsSemibounded := by
  have hD := isLocallyBounded_grad (𝕜 := 𝕜) (F := F) (stdOrthonormalBasis ℝ E) μ
  have h1 := testLaplacian_le (𝕜 := 𝕜) (F := F) (stdOrthonormalBasis ℝ E) hU hν
  have h2 := isClosed_dirichletOp hD hU hν
  exact LinearPMap.isSemibounded_of_le_adjointCompSelf h2 (hD.dense_domain_dirichletOp hU hν) h1

theorem dense_domain_testLaplacian (hU : IsOpen U) (hν : ν = μ.restrict U) :
    Dense ((testLaplacian 𝕜 F U ν).domain : Set (Lp F 2 ν)) := by
  rw [domain_testLaplacian (stdOrthonormalBasis ℝ E) hU hν]
  exact (isLocallyBounded_grad (𝕜 := 𝕜) (F := F) _ μ).dense_domain_testOpOn hU hν

/-- **The Friedrichs extension of `-Δ` on the test functions in `U`** is `T† T`, where `T` is the
closed gradient with the condition of Dirichlet. -/
theorem friedrichs_testLaplacian (hU : IsOpen U) (hν : ν = μ.restrict U) :
    (isSemibounded_testLaplacian (𝕜 := 𝕜) (F := F) hU hν).friedrichs =
      ((grad 𝕜 F b).dirichletOp U ν).adjointCompSelf := by
  refine (isSemibounded_testLaplacian hU hν).friedrichs_eq_adjointCompSelf
    (isClosed_dirichletOp (isLocallyBounded_grad b μ) hU hν) (dense_domain_testLaplacian hU hν)
    (testLaplacian_le b hU hν) ?_
  rw [domain_testLaplacian b hU hν]
  exact hasCore_dirichletOp ..

/-! ### The spectrum -/

/-- **The lower bound of the spectrum.** If `U` lies between two parallel hyperplanes with the
distance `2 R`, then `‖u‖² ≤ (2 R)² ⟪-Δ u, u⟫`. -/
theorem norm_sq_le_re_inner_friedrichs_testLaplacian (hU : IsOpen U) (hν : ν = μ.restrict U)
    (i : ι) {c R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ x ∈ U, |⟪b i, x⟫_ℝ - c| ≤ R) {u g : Lp F 2 ν}
    (h : (u, g) ∈ (isSemibounded_testLaplacian (𝕜 := 𝕜) (F := F) hU hν).friedrichs.graph) :
    ‖u‖ ^ 2 ≤ (2 * R) ^ 2 * RCLike.re ⟪g, u⟫_𝕜 := by
  rw [friedrichs_testLaplacian b hU hν, LinearPMap.mem_graph_adjointCompSelf_iff
    ((isLocallyBounded_grad (𝕜 := 𝕜) (F := F) b μ).dense_domain_dirichletOp hU hν)] at h
  obtain ⟨hu, h1⟩ := h
  have h2 := norm_le_dirichletOp_grad b hU hν i hR0 hR ⟨u, hu⟩
  rw [← h1 ⟨u, hu⟩, inner_self_eq_norm_sq, ← mul_pow]
  gcongr

/-- **The condition of Dirichlet in a bounded open set `U`.** There is a Hilbert basis of `L²(U)` of
eigenvectors of the Friedrichs extension of `-Δ`. The eigenvalues are positive, and they tend to
infinity. -/
theorem exists_hilbertBasis_friedrichs_testLaplacian [Nontrivial E] [FiniteDimensional 𝕜 F]
    (hU : IsOpen U) (hν : ν = μ.restrict U) (hb : Bornology.IsBounded U) :
    ∃ (κ : Type) (v : HilbertBasis κ 𝕜 (Lp F 2 ν)) (l : κ → ℝ),
      (∀ k, v k ∈ (isSemibounded_testLaplacian (𝕜 := 𝕜) (F := F) hU hν).friedrichs.eigenspace
        (l k : 𝕜)) ∧ (∀ k, 0 < l k) ∧ Tendsto l cofinite atTop := by
  set b := stdOrthonormalBasis ℝ E
  have hD := isLocallyBounded_grad (𝕜 := 𝕜) (F := F) b μ
  have hS := isSemibounded_testLaplacian (𝕜 := 𝕜) (F := F) hU hν
  have hT := isClosed_dirichletOp hD hU hν
  have hd := hD.dense_domain_dirichletOp hU hν
  have h0 := (LinearPMap.hasCompactEmbedding_adjointCompSelf_iff hT hd).2
    (hasCompactEmbedding_dirichletOp_grad b hU hν hb)
  have h1 : hS.friedrichs.HasCompactEmbedding := by
    rw [friedrichs_testLaplacian b hU hν]
    exact h0
  obtain ⟨κ, v, l, h2, h3⟩ := hS.isClosable_form.isClosed_closure.exists_hilbertBasis_eigenvectors
    (hS.dense_domain_closure_form (dense_domain_testLaplacian hU hν)) h1
  refine ⟨κ, v, l, h2, fun k => ?_, h3⟩
  obtain ⟨i⟩ : Nonempty (Fin (Module.finrank ℝ E)) := b.toBasis.index_nonempty
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have h8 (x : E) (hx : x ∈ U) : |⟪b i, x⟫_ℝ - 0| ≤ max R 0 := by
    rw [sub_zero]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1, one_mul]
    exact (hR x hx).trans (le_max_left _ _)
  have h7 : (v k, (l k : 𝕜) • v k) ∈ hS.friedrichs.graph := LinearPMap.mem_eigenspace_iff.1 (h2 k)
  have h4 := norm_sq_le_re_inner_friedrichs_testLaplacian b hU hν i (le_max_right R 0) h8 h7
  rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    v.orthonormal.1, one_pow, mul_one] at h4
  by_contra h5
  have h6 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (2 * max R 0)) (not_lt.1 h5)
  linarith

end laplacian
