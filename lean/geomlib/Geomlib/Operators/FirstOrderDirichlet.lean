/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.ExtendZero
import Geomlib.Operators.FirstOrderEstimates

/-!
# Operators of first order in an open set, with the condition of Dirichlet

Let `D` be an operator of first order on `E`, and let `U` be an open set. We consider `D` on the
smooth functions with compact support in `U`, as an operator in `L²(U)`. Its closure is the operator
`D` with the condition of Dirichlet at the boundary of `U`. If `D` is the gradient, then the domain
of the closure is the space that is often written `H¹₀(U)`.

The extension by zero maps the domain of this closure to the domain of the closed operator `D` in
`L²(E)`. If `U` is bounded, then the elements have their supports in one bounded set. So the theorem
of Rellich gives **compact embedding, for every bounded open set**, without any condition on its
boundary.

The measure on `U` is an argument `ν` with the hypothesis `ν = μ.restrict U`. So the case `U = E`
is contained with the measure `μ` itself.

## Main definitions

* `FirstOrder.testOpOn D U ν`: `D` on the smooth functions with compact support in `U`.
* `FirstOrder.dirichletOp D U ν`: its closure.

## Main statements

* `FirstOrder.IsLocallyBounded.dense_domain_testOpOn`, `FirstOrder.isClosable_testOpOn`,
  `FirstOrder.testOpOn_formalAdjoint_le`.
* `FirstOrder.extendZero_mem_graph_closedOp`: the extension by zero.
* `FirstOrder.IsElliptic.hasCompactEmbedding_dirichletOp`: **compact embedding for bounded `U`**.
* `FirstOrder.mem_graph_adjointCompSelf_dirichletOp`: the operator `D† D` on test functions.
* `FirstOrder.testOpOn_univ`, `FirstOrder.dirichletOp_univ`: the case `U = E`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace LinearPMap
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E]

namespace FirstOrder

/-! ### The operator on test functions in an open set -/

section testOpOn

variable (D : FirstOrder 𝕜 E F F') (U : Set E) (ν : Measure E)

/-- The pairs of classes `(φ, D φ)` in `L²(ν)`, for smooth functions `φ` with compact support in
`U`. -/
def testGraphOn : Submodule 𝕜 (Lp F 2 ν × Lp F' 2 ν) where
  carrier := {p | ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
    p.1 =ᵐ[ν] φ ∧ p.2 =ᵐ[ν] D.apply φ}
  add_mem' := by
    rintro p q ⟨φ, hφ, hφc, hφU, h1, h2⟩ ⟨ψ, hψ, hψc, hψU, h3, h4⟩
    refine ⟨φ + ψ, hφ.add hψ, hφc.add hψc, (tsupport_add φ ψ).trans (union_subset hφU hψU),
      (Lp.coeFn_add _ _).trans (h1.add h3), (Lp.coeFn_add _ _).trans ((h2.add h4).trans ?_)⟩
    rw [D.apply_add (hφ.differentiable (by simp)) (hψ.differentiable (by simp))]
  zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, by simp [tsupport],
    Lp.coeFn_zero _ _ _, by
      rw [apply_zero]
      exact Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c p ⟨φ, hφ, hφc, hφU, h1, h2⟩
    refine ⟨c • φ, hφ.const_smul c, hφc.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) φ).trans hφU,
      (Lp.coeFn_smul _ _).trans (h1.const_smul c),
      (Lp.coeFn_smul _ _).trans ((h2.const_smul c).trans ?_)⟩
    rw [D.apply_smul (hφ.differentiable (by simp))]

/-- The operator `D` in `L²(ν)` on the smooth functions with compact support in `U`. Here `ν` is the
restriction to `U` of a Haar measure. -/
noncomputable def testOpOn : Lp F 2 ν →ₗ.[𝕜] Lp F' 2 ν := (D.testGraphOn U ν).toLinearPMap

/-- **The operator `D` in the open set `U` with the condition of Dirichlet**: the closure of `D` on
the smooth functions with compact support in `U`. -/
noncomputable def dirichletOp : Lp F 2 ν →ₗ.[𝕜] Lp F' 2 ν := (D.testOpOn U ν).closure

/-- The test functions are a core, by definition. -/
theorem hasCore_dirichletOp : (D.dirichletOp U ν).HasCore (D.testOpOn U ν).domain :=
  LinearPMap.closureHasCore _

/-- For `U = E` this is the operator on all smooth functions with compact support. -/
theorem testOpOn_univ : D.testOpOn univ ν = D.testOp ν := by
  have h : D.testGraphOn univ ν = D.testGraph ν := by
    ext p
    exact exists_congr fun φ => and_congr_right fun _ => and_congr_right fun _ =>
      and_iff_right (subset_univ _)
  rw [testOpOn, h, testOp]

/-- For `U = E` there is no condition: `D.dirichletOp` is the closed operator in `L²(E)`. -/
theorem dirichletOp_univ : D.dirichletOp univ ν = D.closedOp ν := by
  rw [dirichletOp, testOpOn_univ, closedOp]

variable {D U ν}

omit [MeasurableSpace E] in
/-- Outside of the support of `φ` the function `D φ` is zero. -/
theorem apply_eq_zero_of_notMem_tsupport {φ : E → F} {x : E} (hx : x ∉ tsupport φ) :
    D.apply φ x = 0 := by
  rw [apply_apply, image_eq_zero_of_notMem_tsupport hx, map_zero, add_zero,
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h), map_zero]

omit [MeasurableSpace E] in
theorem tsupport_apply_subset (φ : E → F) : tsupport (D.apply φ) ⊆ tsupport φ :=
  closure_minimal (fun _ hx => by_contra fun h => hx (apply_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport _)

variable {μ : Measure E}

/-- The class of a test function in `L²(U)` determines the function. -/
theorem mem_graph_testOpOn_iff [μ.IsOpenPosMeasure] (hU : IsOpen U)
    (hν : ν = μ.restrict U) {u : Lp F 2 ν} {w : Lp F' 2 ν} :
    (u, w) ∈ (D.testOpOn U ν).graph ↔ ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ U ∧ u =ᵐ[ν] φ ∧ w =ᵐ[ν] D.apply φ := by
  rw [testOpOn, Submodule.toLinearPMap_graph_eq]
  · rfl
  · subst hν
    rintro ⟨u, w⟩ ⟨φ, hφ, -, hφU, h1, h2⟩ (rfl : u = 0)
    have h3 : φ = 0 := by
      funext x
      by_cases hx : x ∈ U
      · exact Measure.eqOn_open_of_ae_eq (h1.symm.trans (Lp.coeFn_zero _ _ _)) hU
          hφ.continuous.continuousOn continuousOn_const hx
      · exact image_eq_zero_of_notMem_tsupport fun h => hx (hφU h)
    rw [h3, apply_zero] at h2
    exact Lp.ext (h2.trans (Lp.coeFn_zero _ _ _).symm)

variable [BorelSpace E]

/-- Every test function in `U` gives an element of the graph. -/
theorem IsLocallyBounded.exists_mem_graph_testOpOn [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    ∃ u w, (u, w) ∈ (D.testOpOn U ν).graph ∧ u =ᵐ[ν] φ ∧ w =ᵐ[ν] D.apply φ := by
  have h1 : MemLp φ 2 ν := hν ▸ (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict U
  have h2 : MemLp (D.apply φ) 2 ν := hν ▸ (hD.memLp_apply (hφ.of_le (by simp)) hφc 2).restrict U
  exact ⟨h1.toLp _, h2.toLp _, (mem_graph_testOpOn_iff hU hν).2
    ⟨φ, hφ, hφc, hφU, h1.coeFn_toLp, h2.coeFn_toLp⟩, h1.coeFn_toLp, h2.coeFn_toLp⟩

theorem IsLocallyBounded.mem_domain_testOpOn_iff [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) {u : Lp F 2 ν} : u ∈ (D.testOpOn U ν).domain ↔
      ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ u =ᵐ[ν] φ := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hφc, hφU, h1, -⟩ :=
      (mem_graph_testOpOn_iff hU hν).1 (LinearPMap.mem_graph _ ⟨u, h⟩)
    exact ⟨φ, hφ, hφc, hφU, h1⟩
  · rintro ⟨φ, hφ, hφc, hφU, h1⟩
    obtain ⟨v, w, h2, h3, -⟩ := hD.exists_mem_graph_testOpOn hU hν hφ hφc hφU
    obtain rfl : u = v := Lp.ext (h1.trans h3.symm)
    exact LinearPMap.mem_domain_of_mem_graph h2

variable [FiniteDimensional ℝ E] [CompleteSpace F]

/-- **The smooth functions with compact support in `U` are dense in `L²(U)`.** -/
theorem IsLocallyBounded.dense_domain_testOpOn [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) : Dense ((D.testOpOn U ν).domain : Set (Lp F 2 ν)) := by
  have := FiniteDimensional.proper_real E
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  have : IsLocallyFiniteMeasure ν := hν ▸ inferInstance
  have hw1 : LocallyIntegrable w ν := (Lp.memLp w).locallyIntegrable one_le_two
  have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := ν) (f := w)
    (hw1.locallyIntegrableOn U) fun g hg hgc hgU => by
      have hi : Integrable (fun x => g x • w x) ν :=
        hw1.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
      refine ext_inner_left 𝕜 fun v => ?_
      rw [inner_zero_right, ← integral_inner hi]
      have h2 : tsupport (fun x => g x • v) ⊆ U := (tsupport_smul_subset_left g _).trans hgU
      obtain ⟨u, w', h3, h4, -⟩ := hD.exists_mem_graph_testOpOn hU hν (hg.smul contDiff_const)
        (hgc.smul_right (f' := fun _ => v)) h2
      have h5 := (Submodule.mem_orthogonal _ _).1 hw u (LinearPMap.mem_domain_of_mem_graph h3)
      rw [L2.inner_def] at h5
      refine (integral_congr_ae ?_).trans h5
      filter_upwards [h4] with x hx
      rw [hx, Pi.smul_apply', RCLike.real_smul_eq_coe_smul (K := 𝕜),
        RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal]
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  have h2 : ∀ᵐ x ∂ν, x ∈ U := hν ▸ ae_restrict_mem hU.measurableSet
  filter_upwards [h1, h2] with x hx hx' using hx hx'

theorem IsLocallyBounded.dense_domain_dirichletOp [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) : Dense ((D.dirichletOp U ν).domain : Set (Lp F 2 ν)) :=
  (hD.dense_domain_testOpOn hU hν).mono (D.testOpOn U ν).le_closure.1

end testOpOn

/-! ### The formal adjoint -/

section adjoint

variable [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] [BorelSpace E] {D : FirstOrder 𝕜 E F F'} {U : Set E} {μ ν : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Green's formula in `U`**, without a boundary term. -/
theorem isFormalAdjoint_testOpOn (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) :
    (D.testOpOn U ν).IsFormalAdjoint (D.formalAdjoint.testOpOn U ν) := by
  intro u v
  obtain ⟨φ, hφ, hφc, hφU, h1, h2⟩ :=
    (mem_graph_testOpOn_iff hU hν).1 (LinearPMap.mem_graph _ u)
  obtain ⟨ψ, hψ, hψc, hψU, h3, h4⟩ :=
    (mem_graph_testOpOn_iff hU hν).1 (LinearPMap.mem_graph _ v)
  have h5 : ∫ x, ⟪D.apply φ x, ψ x⟫_𝕜 ∂ν = ∫ x, ⟪φ x, D.formalAdjoint.apply ψ x⟫_𝕜 ∂ν := by
    rw [hν, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    · exact integral_inner_apply hD (hφ.of_le (by simp)) (hψ.of_le (by simp)) hψc
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφU h), inner_zero_left]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψU h), inner_zero_right]
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (h5.trans (integral_congr_ae ?_))
  · filter_upwards [h2, h3] with x hx hx'
    rw [hx, hx']
  · filter_upwards [h1, h4] with x hx hx'
    rw [hx, hx']

theorem testOpOn_formalAdjoint_le (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) : D.formalAdjoint.testOpOn U ν ≤ (D.testOpOn U ν)† :=
  LinearPMap.IsFormalAdjoint.le_adjoint (hD.dense_domain_testOpOn hU hν)
    (isFormalAdjoint_testOpOn hD hU hν)

theorem isClosable_testOpOn (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) : (D.testOpOn U ν).IsClosable := by
  have h := testOpOn_formalAdjoint_le hD.formalAdjoint hU hν
  rw [formalAdjoint_formalAdjoint] at h
  exact (LinearPMap.adjoint_isClosed
    (hD.formalAdjoint.dense_domain_testOpOn hU hν)).isClosable.leIsClosable h

/-- The graph of the closure is the closure of the graph. -/
theorem coe_graph_dirichletOp (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) : ((D.dirichletOp U ν).graph : Set (Lp F 2 ν × Lp F' 2 ν)) =
      closure (D.testOpOn U ν).graph := by
  rw [dirichletOp, ← (isClosable_testOpOn hD hU hν).graph_closure_eq_closure_graph,
    Submodule.topologicalClosure_coe]

/-- An estimate `‖u‖ ≤ C ‖D u‖` for the test functions is true for the closed operator. -/
theorem norm_le_dirichletOp (hD : D.IsLocallyBounded μ) (hU : IsOpen U) (hν : ν = μ.restrict U)
    {C : ℝ} (h : ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ (u : Lp F 2 ν) (w : Lp F' 2 ν), u =ᵐ[ν] φ → w =ᵐ[ν] D.apply φ → ‖u‖ ≤ C * ‖w‖)
    (u : (D.dirichletOp U ν).domain) : ‖(u : Lp F 2 ν)‖ ≤ C * ‖D.dirichletOp U ν u‖ := by
  have h1 : ((D.testOpOn U ν).graph : Set (Lp F 2 ν × Lp F' 2 ν)) ⊆
      {p | ‖p.1‖ ≤ C * ‖p.2‖} := by
    rintro ⟨v, w⟩ hp
    obtain ⟨φ, hφ, hφc, hφU, h4, h5⟩ := (mem_graph_testOpOn_iff hU hν).1 hp
    exact h φ hφ hφc hφU v w h4 h5
  have h2 : IsClosed {p : Lp F 2 ν × Lp F' 2 ν | ‖p.1‖ ≤ C * ‖p.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  have h3 := closure_minimal h1 h2
  rw [← coe_graph_dirichletOp hD hU hν] at h3
  have h4 : ((u : Lp F 2 ν), D.dirichletOp U ν u) ∈ (D.dirichletOp U ν).graph :=
    LinearPMap.mem_graph _ u
  generalize D.dirichletOp U ν u = w at h4 ⊢
  exact h3 h4

theorem isClosed_dirichletOp (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) : (D.dirichletOp U ν).IsClosed :=
  (isClosable_testOpOn hD hU hν).closure_isClosed

/-- **The operator `D† D`** on a test function `φ` in `U` for which `D φ` is smooth. -/
theorem mem_graph_adjointCompSelf_dirichletOp (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (hDφ : ContDiff ℝ ∞ (D.apply φ)) {u w : Lp F 2 ν} (hu : u =ᵐ[ν] φ)
    (hw : w =ᵐ[ν] D.formalAdjoint.apply (D.apply φ)) :
    (u, w) ∈ (D.dirichletOp U ν).adjointCompSelf.graph := by
  have hd := hD.dense_domain_testOpOn hU hν
  have hs := D.tsupport_apply_subset φ
  obtain ⟨u', v, h1, h2, h3⟩ := hD.exists_mem_graph_testOpOn hU hν hφ hφc hφU
  obtain ⟨v', w', h4, h5, h6⟩ := hD.formalAdjoint.exists_mem_graph_testOpOn hU hν hDφ
    (hφc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hφU)
  obtain rfl : u = u' := Lp.ext (hu.trans h2.symm)
  obtain rfl : v = v' := Lp.ext (h3.trans h5.symm)
  obtain rfl : w = w' := Lp.ext (hw.trans h6.symm)
  refine LinearPMap.mem_graph_adjointCompSelf_iff_exists.2
    ⟨v, LinearPMap.le_graph_of_le (LinearPMap.le_closure _) h1, ?_⟩
  rw [dirichletOp, LinearPMap.adjoint_closure hd]
  exact LinearPMap.le_graph_of_le (testOpOn_formalAdjoint_le hD hU hν) h4

end adjoint

/-! ### The extension by zero -/

section extendZero

variable [BorelSpace E] {D : FirstOrder 𝕜 E F F'} {U : Set E} {μ : Measure E}

/-- The extension by zero maps a test function in `U` to the same test function in `E`. -/
theorem extendZero_mem_graph_testOp [μ.IsOpenPosMeasure] (hU : IsOpen U) {u : Lp F 2 (μ.restrict U)}
    {w : Lp F' 2 (μ.restrict U)} (h : (u, w) ∈ (D.testOpOn U (μ.restrict U)).graph) :
    (Lp.extendZero 𝕜 hU.measurableSet u, Lp.extendZero 𝕜 hU.measurableSet w) ∈
      (D.testOp μ).graph := by
  obtain ⟨φ, hφ, hφc, hφU, h1, h2⟩ := (mem_graph_testOpOn_iff hU rfl).1 h
  exact mem_graph_testOp_iff.2 ⟨φ, hφ, hφc,
    Lp.extendZero_ae_eq _ h1 fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφU h),
    Lp.extendZero_ae_eq _ h2 fun x hx => apply_eq_zero_of_notMem_tsupport fun h => hx (hφU h)⟩

variable [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] [μ.IsAddHaarMeasure]

/-- **The extension by zero** maps the domain of `D` with the condition of Dirichlet to the domain
of the closed operator `D` in `L²(E)`, and it commutes with `D`. -/
theorem extendZero_mem_graph_closedOp (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    {u : Lp F 2 (μ.restrict U)} {w : Lp F' 2 (μ.restrict U)}
    (h : (u, w) ∈ (D.dirichletOp U (μ.restrict U)).graph) :
    (Lp.extendZero 𝕜 hU.measurableSet u, Lp.extendZero 𝕜 hU.measurableSet w) ∈
      (D.closedOp μ).graph := by
  rw [← SetLike.mem_coe, coe_graph_dirichletOp hD hU rfl] at h
  rw [closedOp, ← (isClosable_testOp hD).graph_closure_eq_closure_graph]
  set J := Lp.extendZero (F := F) (p := 2) (μ := μ) 𝕜 hU.measurableSet
  set J' := Lp.extendZero (F := F') (p := 2) (μ := μ) 𝕜 hU.measurableSet
  exact map_mem_closure (f := Prod.map J J') (J.continuous.prodMap J'.continuous) h
    fun p hp => extendZero_mem_graph_testOp hU hp

/-! ### Compact embedding -/

/-- **Rellich's theorem in a bounded open set**, for an elliptic operator of first order with the
condition of Dirichlet. There is no condition on the boundary of `U`. -/
theorem IsElliptic.hasCompactEmbedding_dirichletOp [FiniteDimensional 𝕜 F] {K : ℝ≥0}
    {ν : Measure E} (h : D.IsElliptic K μ) (hD : D.IsLocallyBounded μ) (hU : IsOpen U)
    (hν : ν = μ.restrict U) (hb : Bornology.IsBounded U) :
    (D.dirichletOp U ν).HasCompactEmbedding := by
  have := FiniteDimensional.proper_real E
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  subst hν
  have hs := hU.measurableSet
  refine h.hasCompactEmbedding_of_isometry hD (isClosed_dirichletOp hD hU rfl)
    (hasCore_dirichletOp ..) (Lp.extendZero 𝕜 hs) (W := fun x => ‖x‖)
    tendsto_norm_cocompact_atTop (max 1 R.toNNReal) fun u _ => ?_
  set J := Lp.extendZero (F := F) (p := 2) (μ := μ) 𝕜 hs
  set J' := Lp.extendZero (F := F') (p := 2) (μ := μ) 𝕜 hs
  set w := D.dirichletOp U (μ.restrict U) u with hw
  refine ⟨J' w, extendZero_mem_graph_closedOp hD hU (LinearPMap.mem_graph _ u), ?_, ?_⟩
  · rw [J'.norm_map]
    have h6 : (1 : ℝ) ≤ (max 1 R.toNNReal : ℝ≥0) := by exact_mod_cast le_max_left _ _
    calc ‖w‖ ≤ 1 * (‖(u : Lp F 2 (μ.restrict U))‖ + ‖w‖) := by
          rw [one_mul]
          exact le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ _ := by gcongr
  · calc ∫⁻ x, ENNReal.ofReal ‖x‖ * ‖J u x‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal R * ‖J u x‖ₑ ^ 2 ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [Lp.coeFn_extendZero (𝕜 := 𝕜) hs (u : Lp F 2 (μ.restrict U))] with x hx
          by_cases hxU : x ∈ U
          · gcongr
            exact hR x hxU
          · rw [hx, indicator_of_notMem hxU]
            simp
      _ = ENNReal.ofReal R * ‖(u : Lp F 2 (μ.restrict U))‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← eLpNorm_two_sq
            (Lp.aestronglyMeasurable _), ← Lp.eNorm_def, J.eNorm_map]
      _ ≤ _ := by
          gcongr
          · exact ENNReal.coe_le_coe.2 (le_max_right _ _)
          · exact le_self_add

end extendZero

end FirstOrder
