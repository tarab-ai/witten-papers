/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.ExtendZero
import Geomlib.Operators.FirstOrderEstimates
import Geomlib.Operators.FormSpectrum

/-!
# The Friedrichs extension of `-d²/dx²`

Let `U` be an open set of real numbers, and `D` the closure in `L²(U)` of `d/dx` on the smooth
functions with compact support in `U`, the test functions of `U`. The Friedrichs extension of
`-d²/dx²` on the test functions is `D† D`. The operator `D D†` is a self-adjoint extension, too.

* **The line.** The domain of the closed form is the space `H¹(ℝ)`.
* **A bounded interval** `(a, b)`. `D u = w` means that `u` is the primitive of `w` with the values
  `u(a) = u(b) = 0`. So `D† D` has the conditions of Dirichlet, with the eigenfunctions
  `sin (n π (x - a) / (b - a))` for `n ≥ 1`. The operator `D D†` is a different one: the constant
  functions are in its kernel. It has the conditions of Neumann.
* **Bounded open sets.** The domain of the form is compactly embedded in `L²(U)`, and there is a
  Hilbert basis of eigenvectors.

The operators act in `L²(μ)` with a measure `μ` which is equal to `volume.restrict U`. In this way
the case of the line is contained with `μ = volume`.

## Main results

* `FriedrichsExamples.friedrichs_testDeriv_two`, `FriedrichsExamples.closure_form_testDeriv_two`:
  the Friedrichs extension is `D† D`, and the closed form is `⟪D u, D v⟫`.
* `FriedrichsExamples.mem_domain_closure_form_univ_iff`: the line.
* `FriedrichsExamples.exists_hilbertBasis_friedrichs_testDeriv_two`: bounded open sets.
* `FriedrichsExamples.mem_graph_closure_testDeriv_Ioo_iff`: the Dirichlet conditions, and
  `FriedrichsExamples.eq_friedrichs_of_dirichlet`: the Friedrichs extension is the only self-adjoint
  extension with these conditions.
* `FriedrichsExamples.exists_sin_mem_eigenspace`, `FriedrichsExamples.ne_zero_of_ae_eq_sin`: the
  functions `sin (n π (x - a) / (b - a))` are in the eigenspaces, and for `n ≥ 1` they are not zero.
* `FriedrichsExamples.neumann_ne_friedrichs`,
  `FriedrichsExamples.not_isEssentiallySelfAdjoint_testDeriv_two`: `-d²/dx²` on the test functions
  of a bounded interval has more than one self-adjoint extension.
-/

open Filter Topology MeasureTheory Set
open scoped LinearPMap InnerProductSpace ContDiff ENNReal NNReal Real

namespace FriedrichsExamples

/-! ### Test functions -/

section test

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The smooth functions with compact support in the set `U` of real numbers. -/
structure IsTest (U : Set ℝ) (φ : ℝ → 𝕜) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  hasCompactSupport : HasCompactSupport φ
  tsupport_subset : tsupport φ ⊆ U

namespace IsTest

variable {U : Set ℝ} {φ ψ η : ℝ → 𝕜}

theorem zero : IsTest U (0 : ℝ → 𝕜) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

theorem add (hφ : IsTest U φ) (hψ : IsTest U ψ) : IsTest U (φ + ψ) :=
  ⟨hφ.contDiff.add hψ.contDiff, hφ.hasCompactSupport.add hψ.hasCompactSupport,
    (tsupport_add φ ψ).trans (union_subset hφ.tsupport_subset hψ.tsupport_subset)⟩

theorem const_smul (hφ : IsTest U φ) (c : 𝕜) : IsTest U (c • φ) :=
  ⟨hφ.contDiff.const_smul c, hφ.hasCompactSupport.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.tsupport_subset⟩

theorem hasDerivAt (hφ : IsTest U φ) (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
  (hφ.contDiff.differentiable (by simp) x).hasDerivAt

protected theorem deriv (hφ : IsTest U φ) : IsTest U (deriv φ) :=
  ⟨(contDiff_infty_iff_deriv.1 hφ.contDiff).2, hφ.hasCompactSupport.deriv,
    tsupport_deriv_subset.trans hφ.tsupport_subset⟩

protected theorem iteratedDeriv (hφ : IsTest U φ) (k : ℕ) : IsTest U (iteratedDeriv k φ) := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem eq_zero (hφ : IsTest U φ) {x : ℝ} (hx : x ∉ U) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset h)

theorem memLp (hφ : IsTest U φ) (p : ℝ≥0∞) : MemLp φ p (volume.restrict U) :=
  (hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport).restrict U

/-- Integration by parts, without a boundary term. -/
theorem integral_inner_deriv_add (hφ : IsTest U φ) (hη : ContDiff ℝ 1 η) :
    ∫ x in U, (⟪φ x, deriv η x⟫_𝕜 + ⟪deriv φ x, η x⟫_𝕜) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [hφ.eq_zero hx, hφ.deriv.eq_zero hx, inner_zero_left, inner_zero_left, add_zero]]
  have h1 := hφ.contDiff.continuous
  have h2 := hφ.deriv.contDiff.continuous
  have h3 := hη.continuous_deriv_one
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => ⟪φ x, η x⟫_𝕜)
    (fun x => (hφ.hasDerivAt x).inner 𝕜 (hη.differentiable one_ne_zero x).hasDerivAt) ?_ ?_
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro hφ.hasCompactSupport fun x hx => ?_)
    rw [image_eq_zero_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_deriv_subset h), inner_zero_left,
      inner_zero_left, add_zero]
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro hφ.hasCompactSupport fun x hx => ?_)
    rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]

end IsTest

end test

/-! ### Derivatives on test functions -/

section operators

variable (𝕜 : Type*) [RCLike 𝕜] (U : Set ℝ) (μ : Measure ℝ)

private theorem iteratedDeriv_const_smul_fun {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (a : 𝕜) (φ : ℝ → 𝕜) :
    iteratedDeriv k (a • φ) = a • iteratedDeriv k φ :=
  funext fun _ => iteratedDeriv_const_smul_field a φ

private theorem iteratedDeriv_zero_fun {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    iteratedDeriv k (0 : ℝ → 𝕜) = 0 := by
  simpa using iteratedDeriv_const_smul_fun k (0 : 𝕜) 0

/-- The graph of the operator `φ ↦ c φ⁽ᵏ⁾` on the smooth functions with compact support in `U`. -/
def testGraph (c : 𝕜) (k : ℕ) : Submodule 𝕜 (Lp 𝕜 2 μ × Lp 𝕜 2 μ) where
  carrier := {z | ∃ φ : ℝ → 𝕜, IsTest U φ ∧ z.1 =ᵐ[μ] φ ∧ z.2 =ᵐ[μ] c • iteratedDeriv k φ}
  zero_mem' := by
    refine ⟨0, .zero, Lp.coeFn_zero _ _ _, (Lp.coeFn_zero _ _ _).trans (.of_eq ?_)⟩
    rw [iteratedDeriv_zero_fun, smul_zero]
  add_mem' := by
    rintro z z' ⟨φ, hφ, h1, h2⟩ ⟨ψ, hψ, h3, h4⟩
    refine ⟨φ + ψ, hφ.add hψ, (Lp.coeFn_add _ _).trans (h1.add h3),
      (Lp.coeFn_add _ _).trans ((h2.add h4).trans (.of_eq ?_))⟩
    rw [← smul_add]
    congr 1
    funext x
    exact (iteratedDeriv_add (hφ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))
      (hψ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))).symm
  smul_mem' := by
    rintro a z ⟨φ, hφ, h1, h2⟩
    refine ⟨a • φ, hφ.const_smul a, (Lp.coeFn_smul _ _).trans (h1.const_smul a),
      (Lp.coeFn_smul _ _).trans ((h2.const_smul a).trans (.of_eq ?_))⟩
    rw [iteratedDeriv_const_smul_fun, smul_comm]

/-- The operator `φ ↦ c φ⁽ᵏ⁾` in `L²(μ)`, on the smooth functions with compact support in `U`. Here
`μ` is the measure of Lebesgue on `U`. -/
noncomputable def testDeriv (c : 𝕜) (k : ℕ) : Lp 𝕜 2 μ →ₗ.[𝕜] Lp 𝕜 2 μ :=
  (testGraph 𝕜 U μ c k).toLinearPMap

variable {𝕜 U μ} {c : 𝕜} {k : ℕ}

theorem mem_graph_testDeriv_iff (hU : IsOpen U) (hμ : μ = volume.restrict U) {u w : Lp 𝕜 2 μ} :
    (u, w) ∈ (testDeriv 𝕜 U μ c k).graph ↔
      ∃ φ : ℝ → 𝕜, IsTest U φ ∧ u =ᵐ[μ] φ ∧ w =ᵐ[μ] c • iteratedDeriv k φ := by
  rw [testDeriv, Submodule.toLinearPMap_graph_eq]
  · rfl
  · subst hμ
    rintro ⟨u, w⟩ ⟨φ, hφ, h1, h2⟩ (rfl : u = 0)
    have h3 : φ = 0 := by
      funext x
      by_cases hx : x ∈ U
      · exact Measure.eqOn_open_of_ae_eq (h1.symm.trans (Lp.coeFn_zero _ _ _)) hU
          hφ.contDiff.continuous.continuousOn continuousOn_const hx
      · exact hφ.eq_zero hx
    rw [h3, iteratedDeriv_zero_fun, smul_zero] at h2
    exact Lp.ext (h2.trans (Lp.coeFn_zero _ _ _).symm)

/-- Every test function gives an element of the graph. -/
theorem exists_mem_graph_testDeriv (hU : IsOpen U) (hμ : μ = volume.restrict U) {φ : ℝ → 𝕜}
    (hφ : IsTest U φ) : ∃ u w, (u, w) ∈ (testDeriv 𝕜 U μ c k).graph ∧ u =ᵐ[μ] φ ∧
      w =ᵐ[μ] c • iteratedDeriv k φ := by
  have h1 : MemLp φ 2 μ := hμ ▸ hφ.memLp 2
  have h2 : MemLp (c • iteratedDeriv k φ) 2 μ := hμ ▸ ((hφ.iteratedDeriv k).const_smul c).memLp 2
  exact ⟨h1.toLp _, h2.toLp _, (mem_graph_testDeriv_iff hU hμ).2
    ⟨φ, hφ, h1.coeFn_toLp, h2.coeFn_toLp⟩, h1.coeFn_toLp, h2.coeFn_toLp⟩

theorem mem_domain_testDeriv_iff (hU : IsOpen U) (hμ : μ = volume.restrict U) {u : Lp 𝕜 2 μ} :
    u ∈ (testDeriv 𝕜 U μ c k).domain ↔ ∃ φ : ℝ → 𝕜, IsTest U φ ∧ u =ᵐ[μ] φ := by
  constructor
  · intro h
    obtain ⟨φ, hφ, h1, -⟩ := (mem_graph_testDeriv_iff hU hμ).1 (LinearPMap.mem_graph _ ⟨u, h⟩)
    exact ⟨φ, hφ, h1⟩
  · rintro ⟨φ, hφ, h1⟩
    obtain ⟨v, w, h2, h3, -⟩ := exists_mem_graph_testDeriv (c := c) (k := k) hU hμ hφ
    obtain rfl : u = v := Lp.ext (h1.trans h3.symm)
    exact LinearPMap.mem_domain_of_mem_graph h2

/-- The test functions in an open set `U` are dense in `L²(U)`. -/
theorem dense_domain_testDeriv (hU : IsOpen U) (hμ : μ = volume.restrict U) :
    Dense ((testDeriv 𝕜 U μ c k).domain : Set (Lp 𝕜 2 μ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  have : IsLocallyFiniteMeasure μ := hμ ▸ inferInstance
  have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ) (f := w)
    (((Lp.memLp w).locallyIntegrable one_le_two).locallyIntegrableOn U) fun g hg hgc hgU => by
      have h2 : IsTest U fun x => (g x : 𝕜) :=
        ⟨(RCLike.ofRealCLM (K := 𝕜)).contDiff.comp hg, hgc.comp_left RCLike.ofReal_zero,
          (tsupport_comp_subset RCLike.ofReal_zero g).trans hgU⟩
      obtain ⟨u, w', h3, h4, -⟩ := exists_mem_graph_testDeriv (c := c) (k := k) hU hμ h2
      have h5 := (Submodule.mem_orthogonal _ _).1 hw u (LinearPMap.mem_domain_of_mem_graph h3)
      rw [L2.inner_def] at h5
      refine (integral_congr_ae ?_).trans h5
      filter_upwards [h4] with x hx
      rw [hx, RCLike.inner_apply, RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul, mul_comm]
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  have h2 : ∀ᵐ x ∂μ, x ∈ U := hμ ▸ ae_restrict_mem hU.measurableSet
  filter_upwards [h1, h2] with x hx hx' using hx hx'

private theorem inner_eq_of_isTest (hμ : μ = volume.restrict U) {φ η : ℝ → 𝕜} (hφ : IsTest U φ)
    (hη : ContDiff ℝ 1 η) {v v' u w : Lp 𝕜 2 μ} (h1 : v =ᵐ[μ] φ) (h2 : v' =ᵐ[μ] deriv φ)
    (h3 : u =ᵐ[μ] η) (h4 : w =ᵐ[μ] fun x => -deriv η x) : ⟪v', u⟫_𝕜 = ⟪v, w⟫_𝕜 := by
  have h5 : ∫ x, (⟪φ x, deriv η x⟫_𝕜 + ⟪deriv φ x, η x⟫_𝕜) ∂μ = 0 := by
    rw [hμ]
    exact hφ.integral_inner_deriv_add hη
  have h6 : ∫ x, (⟪v' x, u x⟫_𝕜 - ⟪v x, w x⟫_𝕜) ∂μ =
      ∫ x, (⟪φ x, deriv η x⟫_𝕜 + ⟪deriv φ x, η x⟫_𝕜) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx3, hx4, inner_neg_right, sub_neg_eq_add, add_comm]
  have h7 := integral_sub (L2.integrable_inner (𝕜 := 𝕜) v' u) (L2.integrable_inner (𝕜 := 𝕜) v w)
  rw [L2.inner_def, L2.inner_def]
  exact sub_eq_zero.1 (h7.symm.trans (h6.trans h5))

/-- For a function `η` of class `C¹` on the line, without any condition at the boundary of `U`, the
class of `η` is in the domain of the adjoint of `d/dx`, and the adjoint maps it to `-η'`. -/
theorem mem_graph_adjoint_testDeriv (hU : IsOpen U) (hμ : μ = volume.restrict U) {η : ℝ → 𝕜}
    (hη : ContDiff ℝ 1 η) {u w : Lp 𝕜 2 μ} (h1 : u =ᵐ[μ] η) (h2 : w =ᵐ[μ] fun x => -deriv η x) :
    (u, w) ∈ (testDeriv 𝕜 U μ 1 1)†.graph := by
  have hd := dense_domain_testDeriv (c := (1 : 𝕜)) (k := 1) hU hμ
  refine (LinearPMap.mem_graph_adjoint_iff hd).2 fun v => ?_
  obtain ⟨φ, hφ, h3, h4⟩ := (mem_graph_testDeriv_iff hU hμ).1 (LinearPMap.mem_graph _ v)
  rw [iteratedDeriv_one, one_smul] at h4
  exact inner_eq_of_isTest hμ hφ hη h3 h4 h1 h2

/-! ### The Friedrichs extension of `-d²/dx²` -/

section friedrichs

variable (hU : IsOpen U) (hμ : μ = volume.restrict U)
include hU hμ

private theorem exists_adjoint_testDeriv {φ : ℝ → 𝕜} (hφ : IsTest U φ) :
    ∃ u w, (u, w) ∈ (testDeriv 𝕜 U μ 1 1)†.graph ∧ u =ᵐ[μ] φ ∧ w =ᵐ[μ] fun x => -deriv φ x := by
  obtain ⟨u, w, -, h1, h2⟩ := exists_mem_graph_testDeriv (c := (-1 : 𝕜)) (k := 1) hU hμ hφ
  have h3 : w =ᵐ[μ] fun x => -deriv φ x := h2.trans (.of_eq (by
    rw [iteratedDeriv_one, neg_one_smul]
    rfl))
  exact ⟨u, w, mem_graph_adjoint_testDeriv hU hμ (hφ.contDiff.of_le (by simp)) h1 h3, h1, h3⟩

theorem dense_domain_adjoint_testDeriv :
    Dense ((testDeriv 𝕜 U μ 1 1)†.domain : Set (Lp 𝕜 2 μ)) := by
  refine (dense_domain_testDeriv (c := (1 : 𝕜)) (k := 1) hU hμ).mono fun u hu => ?_
  obtain ⟨φ, hφ, h1⟩ := (mem_domain_testDeriv_iff hU hμ).1 hu
  obtain ⟨v, w, h2, h3, -⟩ := exists_adjoint_testDeriv hU hμ hφ
  obtain rfl : u = v := Lp.ext (h1.trans h3.symm)
  exact LinearPMap.mem_domain_of_mem_graph h2

theorem isClosable_testDeriv : (testDeriv 𝕜 U μ 1 1).IsClosable := by
  have hd := dense_domain_testDeriv (c := (1 : 𝕜)) (k := 1) hU hμ
  exact (LinearPMap.adjoint_isClosed (dense_domain_adjoint_testDeriv hU hμ)).isClosable.leIsClosable
    (LinearPMap.IsFormalAdjoint.le_adjoint (dense_domain_adjoint_testDeriv hU hμ)
      (LinearPMap.adjoint_isFormalAdjoint hd))

theorem dense_domain_closure_testDeriv :
    Dense ((testDeriv 𝕜 U μ 1 1).closure.domain : Set (Lp 𝕜 2 μ)) :=
  (dense_domain_testDeriv hU hμ).mono (testDeriv 𝕜 U μ 1 1).le_closure.1

/-- `-d²/dx²` on the test functions is a restriction of `D† D`. -/
theorem testDeriv_two_le : testDeriv 𝕜 U μ (-1) 2 ≤
    (testDeriv 𝕜 U μ 1 1).closure.adjointCompSelf := by
  have hd := dense_domain_testDeriv (c := (1 : 𝕜)) (k := 1) hU hμ
  refine LinearPMap.le_of_le_graph ?_
  rintro ⟨u, w⟩ h
  obtain ⟨φ, hφ, h1, h2⟩ := (mem_graph_testDeriv_iff hU hμ).1 h
  obtain ⟨u', v, h3, h4, h5⟩ := exists_mem_graph_testDeriv (c := (1 : 𝕜)) (k := 1) hU hμ hφ
  obtain ⟨v', w', h6, h7, h8⟩ := exists_adjoint_testDeriv hU hμ hφ.deriv
  obtain rfl : u = u' := Lp.ext (h1.trans h4.symm)
  rw [iteratedDeriv_one, one_smul] at h5
  rw [iteratedDeriv_succ, iteratedDeriv_one, neg_one_smul] at h2
  obtain rfl : v = v' := Lp.ext (h5.trans h7.symm)
  obtain rfl : w = w' := Lp.ext (h2.trans h8.symm)
  refine LinearPMap.mem_graph_adjointCompSelf_iff_exists.2
    ⟨v, LinearPMap.le_graph_of_le (LinearPMap.le_closure _) h3, ?_⟩
  rwa [LinearPMap.adjoint_closure hd]

/-- `-d²/dx²` on the test functions is a restriction of `D D†`. -/
theorem testDeriv_two_le' : testDeriv 𝕜 U μ (-1) 2 ≤
    (testDeriv 𝕜 U μ 1 1)†.adjointCompSelf := by
  have hd := dense_domain_testDeriv (c := (1 : 𝕜)) (k := 1) hU hμ
  refine LinearPMap.le_of_le_graph ?_
  rintro ⟨u, w⟩ h
  obtain ⟨φ, hφ, h1, h2⟩ := (mem_graph_testDeriv_iff hU hμ).1 h
  obtain ⟨u', v, h3, h4, h5⟩ := exists_adjoint_testDeriv hU hμ hφ
  obtain ⟨v', w', h6, h7, h8⟩ := exists_mem_graph_testDeriv (c := (1 : 𝕜)) (k := 1) hU hμ
    (hφ.deriv.const_smul (-1))
  obtain rfl : u = u' := Lp.ext (h1.trans h4.symm)
  obtain rfl : v = v' := Lp.ext (h5.trans ((EventuallyEq.of_eq (by
    rw [neg_one_smul]
    rfl)).trans h7.symm))
  obtain rfl : w = w' := Lp.ext (h2.trans ((EventuallyEq.of_eq (by
    rw [iteratedDeriv_const_smul_fun, iteratedDeriv_succ, iteratedDeriv_one, one_smul,
      iteratedDeriv_one])).trans h8.symm))
  refine LinearPMap.mem_graph_adjointCompSelf_iff_exists.2 ⟨v, h3, ?_⟩
  exact LinearPMap.le_graph_of_le (LinearPMap.IsFormalAdjoint.le_adjoint
    (dense_domain_adjoint_testDeriv hU hμ) (LinearPMap.adjoint_isFormalAdjoint hd)) h6

/-- `-d²/dx²` on the test functions is not negative. -/
theorem re_inner_testDeriv_two_nonneg (u : (testDeriv 𝕜 U μ (-1) 2).domain) :
    0 ≤ RCLike.re ⟪testDeriv 𝕜 U μ (-1) 2 u, u⟫_𝕜 := by
  have hd := dense_domain_closure_testDeriv (𝕜 := 𝕜) hU hμ
  have hle := testDeriv_two_le (𝕜 := 𝕜) hU hμ
  have h2 := LinearPMap.inner_adjointCompSelf hd ⟨u, hle.1 u.2⟩
    ⟨u, LinearPMap.domain_adjointCompSelf_le (hle.1 u.2)⟩
  rw [hle.2 (x := u) (y := ⟨u, hle.1 u.2⟩) rfl]
  exact (inner_self_nonneg (𝕜 := 𝕜)).trans (congrArg RCLike.re h2).ge

theorem isSemibounded_testDeriv_two : (testDeriv 𝕜 U μ (-1) 2).IsSemibounded := by
  have hT := (isClosable_testDeriv (𝕜 := 𝕜) hU hμ).closure_isClosed
  have hd := dense_domain_closure_testDeriv (𝕜 := 𝕜) hU hμ
  have hle := testDeriv_two_le (𝕜 := 𝕜) hU hμ
  have h1 (u : (testDeriv 𝕜 U μ (-1) 2).domain) := hle.2 (x := u) (y := ⟨u, hle.1 u.2⟩) rfl
  refine ⟨fun u v => ?_, 0, fun u => ?_⟩
  · rw [h1, h1]
    exact (LinearPMap.isSelfAdjoint_adjointCompSelf hT hd).isEssentiallySelfAdjoint.isFormalAdjoint
      ⟨u, hle.1 u.2⟩ ⟨v, hle.1 v.2⟩
  · rw [zero_mul]
    exact re_inner_testDeriv_two_nonneg hU hμ u

/-- **Every open set `U` of real numbers.** The Friedrichs extension of `-d²/dx²` on the test
functions of `U` is `D† D`, where `D` is the closure of `d/dx` on the test functions. -/
theorem friedrichs_testDeriv_two : (isSemibounded_testDeriv_two (𝕜 := 𝕜) hU hμ).friedrichs =
    (testDeriv 𝕜 U μ 1 1).closure.adjointCompSelf := by
  refine (isSemibounded_testDeriv_two hU hμ).friedrichs_eq_adjointCompSelf
    (isClosable_testDeriv hU hμ).closure_isClosed (dense_domain_testDeriv hU hμ)
    (testDeriv_two_le hU hμ) ?_
  have h1 : (testDeriv 𝕜 U μ (-1) 2).domain = (testDeriv 𝕜 U μ 1 1).domain :=
    Submodule.ext fun u => (mem_domain_testDeriv_iff hU hμ).trans
      (mem_domain_testDeriv_iff hU hμ).symm
  rw [h1]
  exact LinearPMap.closureHasCore _

/-- The Friedrichs extension of `-d²/dx²` is not negative. -/
theorem re_inner_friedrichs_testDeriv_two_nonneg
    (u : (isSemibounded_testDeriv_two (𝕜 := 𝕜) hU hμ).friedrichs.domain) :
    0 ≤ RCLike.re ⟪(isSemibounded_testDeriv_two (𝕜 := 𝕜) hU hμ).friedrichs u, u⟫_𝕜 := by
  have h := (isSemibounded_testDeriv_two (𝕜 := 𝕜) hU hμ).le_re_inner_friedrichs (c := 0)
    (dense_domain_testDeriv hU hμ)
    (fun u => by rw [zero_mul]; exact re_inner_testDeriv_two_nonneg hU hμ u) u
  rwa [zero_mul] at h

/-- The closed form of `-d²/dx²` is `⟪D u, D v⟫`. -/
theorem closure_form_testDeriv_two :
    (isSemibounded_testDeriv_two (𝕜 := 𝕜) hU hμ).form.closure =
      .ofLinearPMap (testDeriv 𝕜 U μ 1 1).closure := by
  have hS := isSemibounded_testDeriv_two (𝕜 := 𝕜) hU hμ
  have hd := dense_domain_closure_testDeriv (𝕜 := 𝕜) hU hμ
  refine hS.isClosable_form.isClosed_closure.eq_of_operator_eq
    (SemiboundedForm.isClosed_ofLinearPMap_iff.2 (isClosable_testDeriv hU hμ).closure_isClosed)
    (hS.dense_domain_closure_form (dense_domain_testDeriv hU hμ)) hd ?_
  rw [SemiboundedForm.operator_ofLinearPMap hd]
  exact friedrichs_testDeriv_two hU hμ

end friedrichs

end operators

/-! ### The line, and bounded open sets -/

section line

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The operator `d/dx` on the line, as an operator of first order. -/
noncomputable def derivOp : FirstOrder 𝕜 ℝ 𝕜 𝕜 where
  symbol := FirstOrder.evalAt 𝕜 ℝ 𝕜 1
  potential _ := 0

theorem derivOp_apply (φ : ℝ → 𝕜) : (derivOp 𝕜).apply φ = deriv φ :=
  funext fun _ => add_zero _

theorem isLocallyBounded_derivOp : (derivOp 𝕜).IsLocallyBounded volume :=
  .of_continuous _ continuous_const

private theorem norm_le_norm_symbol (T : ℝ →L[ℝ] 𝕜) : ‖T‖ ≤ ‖(derivOp 𝕜).symbol T‖ := by
  refine T.opNorm_le_bound (norm_nonneg _) fun x => ?_
  have h1 : T x = x • T 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h1, norm_smul, mul_comm]
  rfl

theorem isElliptic_derivOp : (derivOp 𝕜).IsElliptic 1 volume :=
  .of_pointwise fun T => by
    rw [NNReal.coe_one, one_mul]
    exact norm_le_norm_symbol 𝕜 T

variable {𝕜}

private theorem testDeriv_univ : testDeriv 𝕜 univ volume 1 1 = (derivOp 𝕜).testOp volume := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun z => ?_)
  rw [mem_graph_testDeriv_iff isOpen_univ Measure.restrict_univ.symm,
    FirstOrder.mem_graph_testOp_iff]
  refine exists_congr fun φ => ?_
  rw [iteratedDeriv_one, one_smul, derivOp_apply, ← and_assoc (a := ContDiff ℝ ∞ φ)]
  exact and_congr_left fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2, subset_univ _⟩⟩

/-- **The line.** The domain of the closed form of `-d²/dx²` is the space `H¹(ℝ)`. -/
theorem mem_domain_closure_form_univ_iff {u : Lp 𝕜 2 (volume : Measure ℝ)} :
    u ∈ (isSemibounded_testDeriv_two (𝕜 := 𝕜) isOpen_univ
      Measure.restrict_univ.symm).form.closure.domain ↔ ∃ u', MemH1 u u' volume := by
  have hD := isLocallyBounded_derivOp 𝕜
  rw [closure_form_testDeriv_two isOpen_univ Measure.restrict_univ.symm, testDeriv_univ]
  change u ∈ ((derivOp 𝕜).closedOp volume).domain ↔ _
  constructor
  · intro hu
    obtain ⟨u', h1, h2, -⟩ := (isElliptic_derivOp 𝕜).exists_hasWeakFDeriv hD
      (LinearPMap.mem_graph _ ⟨u, hu⟩)
    refine ⟨u', h1, Lp.memLp u, (Lp.memLp ((derivOp 𝕜).closedOp volume ⟨u, hu⟩)).of_le ?_ ?_⟩
    · exact (locallyIntegrableOn_univ.1 h1.locallyIntegrableOn_deriv).aestronglyMeasurable
    · refine h2.mono fun x hx => (norm_le_norm_symbol 𝕜 (u' x)).trans_eq ?_
      rw [hx]
      exact congrArg _ (add_zero _).symm
  · rintro ⟨u', h1⟩
    have h2 : MemLp ((derivOp 𝕜).applyWith u u') 2 volume := by
      rw [show (derivOp 𝕜).applyWith u u' = fun x => (derivOp 𝕜).symbol (u' x) from
        funext fun _ => add_zero _]
      exact (derivOp 𝕜).symbol.comp_memLp' h1.memLp_deriv
    exact LinearPMap.mem_domain_of_mem_graph
      (FirstOrder.mem_graph_closedOp_of_hasWeakFDeriv hD h1.hasWeakFDeriv (EventuallyEq.refl _ _)
        h2.coeFn_toLp)

variable {U : Set ℝ} {μ : Measure ℝ}

/-- **Bounded open sets**: the domain of the closure of `d/dx` is compactly embedded in `L²(U)`. -/
theorem hasCompactEmbedding_closure_testDeriv (hU : IsOpen U) (hμ : μ = volume.restrict U)
    (hb : Bornology.IsBounded U) : (testDeriv 𝕜 U μ 1 1).closure.HasCompactEmbedding := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hT := isClosable_testDeriv (𝕜 := 𝕜) hU hμ
  subst hμ
  have hs := hU.measurableSet
  let J : Lp 𝕜 2 (volume.restrict U) →ₗᵢ[𝕜] Lp 𝕜 2 (volume : Measure ℝ) := Lp.extendZero 𝕜 hs
  refine (isElliptic_derivOp 𝕜).hasCompactEmbedding_of_isometry (isLocallyBounded_derivOp 𝕜)
    hT.closure_isClosed (LinearPMap.closureHasCore _) J (W := fun x => ‖x‖)
    tendsto_norm_cocompact_atTop (max 1 R.toNNReal) fun u hu => ?_
  set w := (testDeriv 𝕜 U (volume.restrict U) 1 1).closure u with hw
  have h1 : ((u : Lp 𝕜 2 (volume.restrict U)), w) ∈
      (testDeriv 𝕜 U (volume.restrict U) 1 1).graph := by
    have h2 := (testDeriv 𝕜 U (volume.restrict U) 1 1).mem_graph ⟨u, hu⟩
    rwa [(testDeriv 𝕜 U (volume.restrict U) 1 1).le_closure.2 (x := ⟨u, hu⟩) (y := u) rfl] at h2
  obtain ⟨φ, hφ, h2, h3⟩ := (mem_graph_testDeriv_iff hU rfl).1 h1
  rw [iteratedDeriv_one, one_smul] at h3
  have h4 : J u =ᵐ[volume] φ := Lp.extendZero_ae_eq hs h2 fun x hx => hφ.eq_zero hx
  have h5 : J w =ᵐ[volume] deriv φ := Lp.extendZero_ae_eq hs h3 fun x hx => hφ.deriv.eq_zero hx
  refine ⟨J w, LinearPMap.le_graph_of_le (LinearPMap.le_closure _)
    (FirstOrder.mem_graph_testOp_iff.2 ⟨φ, hφ.contDiff, hφ.hasCompactSupport, h4, ?_⟩), ?_, ?_⟩
  · rwa [derivOp_apply]
  · rw [J.norm_map]
    have h6 : (1 : ℝ) ≤ (max 1 R.toNNReal : ℝ≥0) := by exact_mod_cast le_max_left _ _
    calc ‖w‖ ≤ 1 * (‖(u : Lp 𝕜 2 (volume.restrict U))‖ + ‖w‖) := by
          rw [one_mul]
          exact le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ _ := by gcongr
  · calc ∫⁻ x, ENNReal.ofReal ‖x‖ * ‖J u x‖ₑ ^ 2
        ≤ ∫⁻ x, ENNReal.ofReal R * ‖J u x‖ₑ ^ 2 := by
          refine lintegral_mono_ae ?_
          filter_upwards [h4] with x hx
          by_cases hxU : x ∈ U
          · gcongr
            exact hR x hxU
          · rw [hx, hφ.eq_zero hxU]
            simp
      _ = ENNReal.ofReal R * ‖(u : Lp 𝕜 2 (volume.restrict U))‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← eLpNorm_two_sq
            (Lp.aestronglyMeasurable _), ← Lp.eNorm_def, J.eNorm_map]
      _ ≤ _ := by
          gcongr
          · exact ENNReal.coe_le_coe.2 (le_max_right _ _)
          · exact le_self_add

/-- **Bounded open sets**: `L²(U)` has a Hilbert basis of eigenvectors of the Friedrichs extension
of `-d²/dx²`, and the eigenvalues tend to infinity. -/
theorem exists_hilbertBasis_friedrichs_testDeriv_two (hU : IsOpen U) (hμ : μ = volume.restrict U)
    (hb : Bornology.IsBounded U) : ∃ (ι : Type) (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) (l : ι → ℝ),
      (∀ i, b i ∈ (isSemibounded_testDeriv_two (𝕜 := 𝕜) hU hμ).friedrichs.eigenspace (l i : 𝕜)) ∧
        Tendsto l cofinite atTop := by
  have hS := isSemibounded_testDeriv_two (𝕜 := 𝕜) hU hμ
  have hT := (isClosable_testDeriv (𝕜 := 𝕜) hU hμ).closure_isClosed
  have hd := dense_domain_closure_testDeriv (𝕜 := 𝕜) hU hμ
  have h1 : hS.friedrichs.HasCompactEmbedding := by
    rw [friedrichs_testDeriv_two hU hμ, LinearPMap.hasCompactEmbedding_adjointCompSelf_iff hT hd]
    exact hasCompactEmbedding_closure_testDeriv hU hμ hb
  exact hS.isClosable_form.isClosed_closure.exists_hilbertBasis_eigenvectors
    (hS.dense_domain_closure_form (dense_domain_testDeriv hU hμ)) h1

end line

/-! ### The interval -/

section interval

variable {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}

/-- A primitive of a test function with the integral zero is a test function. -/
theorem IsTest.primitive {ψ : ℝ → 𝕜} (hab : a < b) (hψ : IsTest (Ioo a b) ψ)
    (h : ∫ t in a..b, ψ t = 0) : IsTest (Ioo a b) fun x => ∫ t in a..x, ψ t := by
  have hc := hψ.contDiff.continuous
  -- the support of `ψ` is contained in a smaller closed interval
  obtain ⟨c, d, hac, hdb, hcd⟩ : ∃ c d, a < c ∧ d < b ∧ tsupport ψ ⊆ Icc c d := by
    have h1 : IsCompact (insert ((a + b) / 2) (tsupport ψ)) :=
      hψ.hasCompactSupport.isCompact.insert _
    have h2 : insert ((a + b) / 2) (tsupport ψ) ⊆ Ioo a b :=
      insert_subset ⟨by linarith, by linarith⟩ hψ.tsupport_subset
    have h3 := insert_nonempty ((a + b) / 2) (tsupport ψ)
    exact ⟨_, _, (h2 (h1.sInf_mem h3)).1, (h2 (h1.sSup_mem h3)).2, fun x hx =>
      ⟨csInf_le h1.bddBelow (mem_insert_of_mem _ hx),
        le_csSup h1.bddAbove (mem_insert_of_mem _ hx)⟩⟩
  have h0 {x y : ℝ} (hxy : ∀ t ∈ uIcc x y, t ∉ Icc c d) : ∫ t in x..y, ψ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => hxy t ht (hcd h), intervalIntegral.integral_zero]
  have h4 (x : ℝ) (hx : x ∉ Icc c d) : ∫ t in a..x, ψ t = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · exact h0 fun t ht h => (ht.2.trans_lt (max_lt hac hx)).not_ge h.1
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
        (hc.intervalIntegrable b x), h, zero_add]
      exact h0 fun t ht h => ((lt_min hdb hx).trans_le ht.1).not_ge h.2
  have h5 (x : ℝ) : HasDerivAt (fun x => ∫ t in a..x, ψ t) (ψ x) x :=
    (hc.integral_hasStrictDerivAt a x).hasDerivAt
  have h6 : tsupport (fun x => ∫ t in a..x, ψ t) ⊆ Icc c d :=
    closure_minimal (fun x hx => by_contra fun h => hx (h4 x h)) isClosed_Icc
  refine ⟨contDiff_infty_iff_deriv.2 ⟨fun x => (h5 x).differentiableAt, ?_⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h6,
    h6.trans fun x hx => ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩⟩
  rw [show deriv (fun x => ∫ t in a..x, ψ t) = ψ from funext fun x => (h5 x).deriv]
  exact hψ.contDiff

private theorem integral_restrict_Ioo {f : ℝ → 𝕜} {x : ℝ} (hx : x ∈ Ioc a b) :
    ∫ t in a..x, f t ∂(volume.restrict (Ioo a b)) = ∫ t in a..x, f t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hx.1.le,
    intervalIntegral.integral_of_le hx.1.le, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc_right hx.2)]

private theorem norm_primitive_le (w : Lp 𝕜 2 (volume.restrict (Ioo a b))) (x : ℝ) :
    ‖∫ t in a..x, w t ∂(volume.restrict (Ioo a b))‖ ≤
      (eLpNorm (fun _ => (1 : ℝ)) 2 (volume.restrict (Ioo a b))).toReal * ‖w‖ := by
  have h1 : Integrable w (volume.restrict (Ioo a b)) := (Lp.memLp w).integrable one_le_two
  have h2 := (memLp_const (1 : ℝ)).integral_norm_mul_norm_le (Lp.memLp w)
  simp only [norm_one, one_mul] at h2
  rw [Lp.norm_def]
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral h1.norm (.of_forall fun _ => norm_nonneg _))).trans h2

private theorem continuous_primitive (w : Lp 𝕜 2 (volume.restrict (Ioo a b))) :
    Continuous fun x => ∫ t in a..x, w t ∂(volume.restrict (Ioo a b)) :=
  intervalIntegral.continuous_primitive
    (fun _ _ => ((Lp.memLp w).integrable one_le_two).intervalIntegrable) a

private theorem memLp_primitive (w : Lp 𝕜 2 (volume.restrict (Ioo a b))) :
    MemLp (fun x => ∫ t in a..x, w t ∂(volume.restrict (Ioo a b))) 2 (volume.restrict (Ioo a b)) :=
  .of_bound (continuous_primitive w).aestronglyMeasurable _ (.of_forall (norm_primitive_le w))

variable (𝕜 a b) in
/-- The integral `x ↦ ∫ₐˣ w`, as a bounded operator in `L²(a, b)`. -/
noncomputable def primitiveL :
    Lp 𝕜 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp 𝕜 2 (volume.restrict (Ioo a b)) :=
  LinearMap.mkContinuous
    { toFun := fun w => (memLp_primitive w).toLp _
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_eq (funext fun x => ?_))
        have h1 (v : Lp 𝕜 2 (volume.restrict (Ioo a b))) := ((Lp.memLp v).integrable
          one_le_two).intervalIntegrable (a := a) (b := x)
        exact (intervalIntegral.integral_congr_ae ((Lp.coeFn_add v w).mono fun t ht _ => ht)).trans
          (intervalIntegral.integral_add (h1 v) (h1 w))
      map_smul' := fun c w => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_eq (funext fun x => ?_))
        exact (intervalIntegral.integral_congr_ae ((Lp.coeFn_smul c w).mono fun t ht _ => ht)).trans
          (intervalIntegral.integral_smul c _) }
    (measureUnivNNReal (volume.restrict (Ioo a b)) ^ (2 : ℝ≥0∞).toReal⁻¹ *
      (eLpNorm (fun _ => (1 : ℝ)) 2 (volume.restrict (Ioo a b))).toReal) fun w => by
    rw [mul_assoc]
    refine Lp.norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [(memLp_primitive w).coeFn_toLp] with x hx
    exact (congrArg _ hx).trans_le (norm_primitive_le w x)

theorem coeFn_primitiveL (w : Lp 𝕜 2 (volume.restrict (Ioo a b))) :
    primitiveL 𝕜 a b w =ᵐ[volume.restrict (Ioo a b)] fun x => ∫ t in a..x, w t := by
  refine (memLp_primitive w).coeFn_toLp.trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact integral_restrict_Ioo ⟨hx.1, hx.2.le⟩

variable (𝕜 a b) in
/-- The constant function `1` in `L²(a, b)`. -/
noncomputable def oneLp : Lp 𝕜 2 (volume.restrict (Ioo a b)) := (memLp_const 1).toLp _

theorem coeFn_oneLp : oneLp 𝕜 a b =ᵐ[volume.restrict (Ioo a b)] fun _ => 1 :=
  (memLp_const 1).coeFn_toLp

theorem inner_oneLp (hab : a < b) (w : Lp 𝕜 2 (volume.restrict (Ioo a b))) :
    ⟪oneLp 𝕜 a b, w⟫_𝕜 = ∫ t in a..b, w t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_oneLp (𝕜 := 𝕜) (a := a) (b := b)] with x hx
  rw [hx, RCLike.inner_apply, map_one, mul_one]

/-- For a test function `φ` the function `φ'` has the integral zero, and `φ` is its primitive. -/
private theorem eq_primitiveL_of_mem_graph (hab : a < b)
    {u w : Lp 𝕜 2 (volume.restrict (Ioo a b))}
    (h : (u, w) ∈ (testDeriv 𝕜 (Ioo a b) (volume.restrict (Ioo a b)) 1 1).graph) :
    u = primitiveL 𝕜 a b w ∧ ⟪oneLp 𝕜 a b, w⟫_𝕜 = 0 := by
  obtain ⟨φ, hφ, h1, h2⟩ := (mem_graph_testDeriv_iff isOpen_Ioo rfl).1 h
  rw [iteratedDeriv_one, one_smul] at h2
  have h3 (x : ℝ) (hx : x ∈ Ioc a b) : ∫ t in a..x, w t = φ x := by
    have h4 : ∫ t in a..x, w t = ∫ t in a..x, deriv φ t := by
      rw [← integral_restrict_Ioo hx, ← integral_restrict_Ioo hx]
      exact intervalIntegral.integral_congr_ae (h2.mono fun t ht _ => ht)
    rw [h4, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hφ.hasDerivAt t)
      (hφ.deriv.contDiff.continuous.intervalIntegrable _ _), hφ.eq_zero left_notMem_Ioo, sub_zero]
  refine ⟨Lp.ext (h1.trans (EventuallyEq.trans ?_ (coeFn_primitiveL w).symm)), ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (h3 x ⟨hx.1, hx.2.le⟩).symm
  · rw [inner_oneLp hab, h3 b (right_mem_Ioc.2 hab), hφ.eq_zero right_notMem_Ioo]

/-- There is a test function with the integral `1`. -/
private theorem exists_isTest_integral_eq_one (hab : a < b) :
    ∃ ρ : ℝ → 𝕜, IsTest (Ioo a b) ρ ∧ ∫ t in a..b, ρ t = 1 := by
  let β : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have h1 : tsupport (β.normed volume) ⊆ Ioo a b := by
    rw [β.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    change (a + b) / 2 - (b - a) / 4 ≤ x ∧ x ≤ (a + b) / 2 + (b - a) / 4 at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨fun x => (β.normed volume x : 𝕜),
    ⟨(RCLike.ofRealCLM (K := 𝕜)).contDiff.comp β.contDiff_normed,
      β.hasCompactSupport_normed.comp_left RCLike.ofReal_zero,
      (tsupport_comp_subset RCLike.ofReal_zero _).trans h1⟩, ?_⟩
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (h1 h), RCLike.ofReal_zero],
    integral_ofReal, β.integral_normed, RCLike.ofReal_one]

/-- **The interval: Dirichlet conditions.** For the closure `D` of `d/dx` on the test functions of
the interval `(a, b)`, `D u = w` means that `u` is the primitive of `w` with `u(a) = 0`, and that
`u(b) = ∫ₐᵇ w = 0`. -/
theorem mem_graph_closure_testDeriv_Ioo_iff (hab : a < b)
    {u w : Lp 𝕜 2 (volume.restrict (Ioo a b))} :
    (u, w) ∈ (testDeriv 𝕜 (Ioo a b) (volume.restrict (Ioo a b)) 1 1).closure.graph ↔
      (∀ᵐ x ∂volume.restrict (Ioo a b), u x = ∫ t in a..x, w t) ∧ ∫ t in a..b, w t = 0 := by
  have hT := isClosable_testDeriv (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b)) rfl
  have key : (u, w) ∈ (testDeriv 𝕜 (Ioo a b) (volume.restrict (Ioo a b)) 1 1).closure.graph ↔
      u = primitiveL 𝕜 a b w ∧ ⟪oneLp 𝕜 a b, w⟫_𝕜 = 0 := by
    constructor
    · intro h
      rw [← hT.graph_closure_eq_closure_graph] at h
      have h1 : IsClosed {z : Lp 𝕜 2 (volume.restrict (Ioo a b)) ×
          Lp 𝕜 2 (volume.restrict (Ioo a b)) |
            z.1 = primitiveL 𝕜 a b z.2 ∧ ⟪oneLp 𝕜 a b, z.2⟫_𝕜 = 0} :=
        (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
      exact closure_minimal (fun z hz => eq_primitiveL_of_mem_graph hab hz) h1 h
    · rintro ⟨rfl, h⟩
      obtain ⟨ρ, hρ, hρ1⟩ := exists_isTest_integral_eq_one (𝕜 := 𝕜) hab
      obtain ⟨r, -, -, hr, -⟩ := exists_mem_graph_testDeriv (c := (1 : 𝕜)) (k := 1)
        (isOpen_Ioo (a := a) (b := b)) rfl hρ
      -- the projection `w ↦ w - ⟪1, w⟫ ρ` maps test functions to derivatives of test functions
      have h1 (g : Lp 𝕜 2 (volume.restrict (Ioo a b))) :
          (primitiveL 𝕜 a b (g - ⟪oneLp 𝕜 a b, g⟫_𝕜 • r), g - ⟪oneLp 𝕜 a b, g⟫_𝕜 • r) ∈
            (testDeriv 𝕜 (Ioo a b) (volume.restrict (Ioo a b)) 1 1).closure.graph := by
        refine (dense_domain_testDeriv (c := (1 : 𝕜)) (k := 1)
          (isOpen_Ioo (a := a) (b := b)) rfl).induction (fun g hg => ?_)
            (hT.closure_isClosed.preimage (by fun_prop)) g
        obtain ⟨ψ, hψ, h2⟩ := (mem_domain_testDeriv_iff isOpen_Ioo rfl).1 hg
        set c : 𝕜 := ⟪oneLp 𝕜 a b, g⟫_𝕜 with hc
        have h3 : ∫ t in a..b, ψ t = c := by
          rw [hc, inner_oneLp hab, ← integral_restrict_Ioo (right_mem_Ioc.2 hab),
            ← integral_restrict_Ioo (right_mem_Ioc.2 hab)]
          exact intervalIntegral.integral_congr_ae (h2.symm.mono fun t ht _ => ht)
        have h4 : IsTest (Ioo a b) (ψ + (-c) • ρ) := hψ.add (hρ.const_smul _)
        have h5 : ∫ t in a..b, (ψ + (-c) • ρ) t = 0 := by
          have h6 := intervalIntegral.integral_add (μ := volume)
            (hψ.contDiff.continuous.intervalIntegrable a b)
            ((hρ.const_smul (-c)).contDiff.continuous.intervalIntegrable a b)
          refine h6.trans ?_
          have h7 : ∫ t in a..b, ((-c) • ρ) t = -c * ∫ t in a..b, ρ t :=
            intervalIntegral.integral_const_mul _ _
          rw [h7, h3, hρ1, mul_one, add_neg_cancel]
        obtain ⟨v, z, h8, h9, h10⟩ := exists_mem_graph_testDeriv (c := (1 : 𝕜)) (k := 1)
          (isOpen_Ioo (a := a) (b := b)) rfl (h4.primitive hab h5)
        rw [iteratedDeriv_one, one_smul, funext fun x =>
          (h4.contDiff.continuous.integral_hasStrictDerivAt a x).hasDerivAt.deriv] at h10
        have h11 : g - c • r = z := by
          refine Lp.ext (EventuallyEq.trans ?_ h10.symm)
          filter_upwards [Lp.coeFn_sub g (c • r), Lp.coeFn_smul c r, h2, hr] with x e1 e2 e3 e4
          rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, e4, sub_eq_add_neg, ← neg_smul]
          rfl
        change (primitiveL 𝕜 a b (g - c • r), g - c • r) ∈ _
        rw [h11, ← (eq_primitiveL_of_mem_graph hab h8).1]
        exact LinearPMap.le_graph_of_le (LinearPMap.le_closure _) h8
      simpa only [h, zero_smul, sub_zero] using h1 w
  rw [key, inner_oneLp hab]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    exact coeFn_primitiveL w
  · exact Lp.ext (EventuallyEq.trans h (coeFn_primitiveL w).symm)

/-- **The Friedrichs extension is the self-adjoint extension with the conditions of Dirichlet**: if
`A` is a self-adjoint extension of `-d²/dx²`, and each `u` in its domain has a square integrable
derivative and the values `u(a) = u(b) = 0`, then `A` is the Friedrichs extension. -/
theorem eq_friedrichs_of_dirichlet (hab : a < b)
    {A : Lp 𝕜 2 (volume.restrict (Ioo a b)) →ₗ.[𝕜] Lp 𝕜 2 (volume.restrict (Ioo a b))}
    (hA : IsSelfAdjoint A) (hSA : testDeriv 𝕜 (Ioo a b) (volume.restrict (Ioo a b)) (-1) 2 ≤ A)
    (h : ∀ u ∈ A.domain, ∃ w : Lp 𝕜 2 (volume.restrict (Ioo a b)),
      (∀ᵐ x ∂volume.restrict (Ioo a b), u x = ∫ t in a..x, w t) ∧ ∫ t in a..b, w t = 0) :
    A = (isSemibounded_testDeriv_two (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b)) rfl).friedrichs := by
  have hd := dense_domain_testDeriv (𝕜 := 𝕜) (c := (-1 : 𝕜)) (k := 2)
    (isOpen_Ioo (a := a) (b := b)) rfl
  refine (isSemibounded_testDeriv_two isOpen_Ioo rfl).eq_friedrichs hd hA hSA fun u hu => ?_
  obtain ⟨w, hw⟩ := h u hu
  rw [closure_form_testDeriv_two isOpen_Ioo rfl]
  exact LinearPMap.mem_domain_of_mem_graph ((mem_graph_closure_testDeriv_Ioo_iff hab).2 hw)

/-! ### Eigenfunctions, and another self-adjoint extension -/

/-- **The functions `sin (n π (x - a) / (b - a))`** are in the kernel of `A - (n π / (b - a))²`,
where `A` is the Friedrichs extension of `-d²/dx²` on `(a, b)`. For `n = 0` the function is zero.
For `n ≥ 1` it is not zero, see `ne_zero_of_ae_eq_sin`, so it is an eigenvector. -/
theorem exists_sin_mem_eigenspace (hab : a < b) (n : ℕ) :
    ∃ u ∈ (isSemibounded_testDeriv_two (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b))
      rfl).friedrichs.eigenspace (((n * π / (b - a)) ^ 2 : ℝ) : 𝕜),
        u =ᵐ[volume.restrict (Ioo a b)] fun x => (Real.sin (n * π / (b - a) * (x - a)) : 𝕜) := by
  set k : ℝ := n * π / (b - a) with hk
  let f (x : ℝ) : 𝕜 := (Real.sin (k * (x - a)) : 𝕜)
  let g (x : ℝ) : 𝕜 := (k * Real.cos (k * (x - a)) : ℝ)
  have hlin (x : ℝ) : HasDerivAt (fun x => k * (x - a)) k x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul k
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    have h := (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt x (hlin x).sin
    rwa [mul_comm] at h
  have hg (x : ℝ) : HasDerivAt g (-((k ^ 2 : ℝ) : 𝕜) * f x) x := by
    refine ((RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt x
      ((hlin x).cos.const_mul k)).congr_deriv ?_
    simp only [f, RCLike.ofRealCLM_apply]
    push_cast
    ring
  have hfc : Continuous f := by fun_prop
  have hgc : ContDiff ℝ 1 g := (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp (by fun_prop)
  have hfm : MemLp f 2 (volume.restrict (Ioo a b)) :=
    .of_bound hfc.aestronglyMeasurable 1 (.of_forall fun x => by
      rw [RCLike.norm_ofReal]
      exact Real.abs_sin_le_one _)
  have hgm : MemLp g 2 (volume.restrict (Ioo a b)) :=
    .of_bound hgc.continuous.aestronglyMeasurable |k| (.of_forall fun x => by
      rw [RCLike.norm_ofReal, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = 0 := by
    have h1 : k * (b - a) = n * π := div_mul_cancel₀ _ (sub_pos.2 hab).ne'
    simp [f, h1, Real.sin_nat_mul_pi]
  have h1 (x : ℝ) (hx : x ∈ Ioc a b) : ∫ t in a..x, hgm.toLp g t = f x := by
    rw [← integral_restrict_Ioo hx, intervalIntegral.integral_congr_ae (g := g)
      (hgm.coeFn_toLp.mono fun t ht _ => ht), integral_restrict_Ioo hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
        (hgc.continuous.intervalIntegrable _ _), hfa, sub_zero]
  refine ⟨hfm.toLp f, ?_, hfm.coeFn_toLp⟩
  rw [LinearPMap.mem_eigenspace_iff, friedrichs_testDeriv_two isOpen_Ioo rfl]
  refine LinearPMap.mem_graph_adjointCompSelf_iff_exists.2 ⟨hgm.toLp g, ?_, ?_⟩
  · refine (mem_graph_closure_testDeriv_Ioo_iff hab).2 ⟨?_, (h1 b (right_mem_Ioc.2 hab)).trans hfb⟩
    filter_upwards [hfm.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hx'
    rw [hx, h1 x ⟨hx'.1, hx'.2.le⟩]
  · have hd := dense_domain_testDeriv (𝕜 := 𝕜) (c := (1 : 𝕜)) (k := 1)
      (isOpen_Ioo (a := a) (b := b)) rfl
    rw [LinearPMap.adjoint_closure hd]
    refine mem_graph_adjoint_testDeriv isOpen_Ioo rfl hgc hgm.coeFn_toLp ?_
    filter_upwards [Lp.coeFn_smul ((k ^ 2 : ℝ) : 𝕜) (hfm.toLp f), hfm.coeFn_toLp] with x e1 e2
    rw [e1, Pi.smul_apply, e2, (hg x).deriv, smul_eq_mul, neg_mul, neg_neg]

/-- For `n ≥ 1` the function `sin (n π (x - a) / (b - a))` is not the zero element of `L²(a, b)`: it
has the value `1` at the point `a + (b - a) / (2 n)`. -/
theorem ne_zero_of_ae_eq_sin (hab : a < b) {n : ℕ} (hn : n ≠ 0)
    {u : Lp 𝕜 2 (volume.restrict (Ioo a b))}
    (hu : u =ᵐ[volume.restrict (Ioo a b)] fun x => (Real.sin (n * π / (b - a) * (x - a)) : 𝕜)) :
    u ≠ 0 := by
  rintro rfl
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 := Measure.eqOn_open_of_ae_eq ((Lp.coeFn_zero 𝕜 2 _).symm.trans hu) isOpen_Ioo
    continuousOn_const (by fun_prop)
  have hx : a + (b - a) / (2 * n) ∈ Ioo a b := by
    refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
    have h2 : (b - a) / (2 * n) < b - a := div_lt_self hba (by linarith)
    linarith
  have h2 : n * π / (b - a) * (a + (b - a) / (2 * n) - a) = π / 2 := by
    rw [add_sub_cancel_left]
    field_simp
  have h3 := h1 hx
  beta_reduce at h3
  rw [h2, Real.sin_pi_div_two, RCLike.ofReal_one] at h3
  exact zero_ne_one h3

/-- **The number `(n π / (b - a))²`, `n ≥ 1`, is an eigenvalue** of the Friedrichs extension of
`-d²/dx²` on `(a, b)`. -/
theorem eigenspace_friedrichs_ne_bot (hab : a < b) {n : ℕ} (hn : n ≠ 0) :
    (isSemibounded_testDeriv_two (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b))
      rfl).friedrichs.eigenspace (((n * π / (b - a)) ^ 2 : ℝ) : 𝕜) ≠ ⊥ := by
  obtain ⟨u, hu, hu'⟩ := exists_sin_mem_eigenspace (𝕜 := 𝕜) hab n
  exact fun h => ne_zero_of_ae_eq_sin hab hn hu' ((Submodule.mem_bot 𝕜).1 (h ▸ hu))

/-- **The Neumann operator** `D D†` on an open set is self-adjoint. By
`FriedrichsExamples.testDeriv_two_le'` it is an extension of `-d²/dx²` on the test functions. -/
theorem isSelfAdjoint_neumann {U : Set ℝ} {μ : Measure ℝ} (hU : IsOpen U)
    (hμ : μ = volume.restrict U) : IsSelfAdjoint (testDeriv 𝕜 U μ 1 1)†.adjointCompSelf := by
  have hd := dense_domain_testDeriv (c := (1 : 𝕜)) (k := 1) hU hμ
  exact LinearPMap.isSelfAdjoint_adjointCompSelf (LinearPMap.adjoint_isClosed hd)
    (dense_domain_adjoint_testDeriv hU hμ)

/-- The constant function `1` is in the kernel of the Neumann operator of the interval. -/
theorem oneLp_mem_graph_neumann : (oneLp 𝕜 a b, (0 : Lp 𝕜 2 (volume.restrict (Ioo a b)))) ∈
    (testDeriv 𝕜 (Ioo a b) (volume.restrict (Ioo a b)) 1 1)†.adjointCompSelf.graph := by
  refine LinearPMap.mem_graph_adjointCompSelf_iff_exists.2 ⟨0, ?_, Submodule.zero_mem _⟩
  refine mem_graph_adjoint_testDeriv isOpen_Ioo rfl (η := fun _ => 1) contDiff_const coeFn_oneLp ?_
  refine (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => ?_)
  simp

/-- The constant function `1` is not in the kernel of the Friedrichs extension. -/
theorem oneLp_notMem_graph_friedrichs (hab : a < b) :
    (oneLp 𝕜 a b, (0 : Lp 𝕜 2 (volume.restrict (Ioo a b)))) ∉
      (isSemibounded_testDeriv_two (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b))
        rfl).friedrichs.graph := by
  intro h
  have hd := dense_domain_closure_testDeriv (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b)) rfl
  rw [friedrichs_testDeriv_two isOpen_Ioo rfl, ← LinearPMap.mem_ker_iff_mem_graph,
    LinearPMap.ker_adjointCompSelf hd, LinearPMap.mem_ker_iff_mem_graph,
    mem_graph_closure_testDeriv_Ioo_iff hab] at h
  have h0 : volume.restrict (Ioo a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    exact sub_pos.2 hab
  have := ae_neBot.2 h0
  have h1 := coeFn_primitiveL (0 : Lp 𝕜 2 (volume.restrict (Ioo a b)))
  rw [map_zero] at h1
  obtain ⟨x, e1, e2, e3, e4⟩ :=
    (h.1.and ((coeFn_oneLp (𝕜 := 𝕜)).and (h1.and (Lp.coeFn_zero 𝕜 2 _)))).exists
  exact one_ne_zero (e2.symm.trans (e1.trans (e3.symm.trans e4)))

/-- **The interval: two self-adjoint extensions.** The Friedrichs extension and the Neumann operator
are different self-adjoint extensions of `-d²/dx²` on the test functions of `(a, b)`. -/
theorem neumann_ne_friedrichs (hab : a < b) :
    (testDeriv 𝕜 (Ioo a b) (volume.restrict (Ioo a b)) 1 1)†.adjointCompSelf ≠
      (isSemibounded_testDeriv_two (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b)) rfl).friedrichs :=
  fun h => oneLp_notMem_graph_friedrichs (𝕜 := 𝕜) hab (h ▸ oneLp_mem_graph_neumann)

/-- `-d²/dx²` on the test functions of a bounded interval is not essentially self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_testDeriv_two (hab : a < b) :
    ¬ (testDeriv 𝕜 (Ioo a b) (volume.restrict (Ioo a b)) (-1) 2).IsEssentiallySelfAdjoint := by
  intro h
  have hS := isSemibounded_testDeriv_two (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b)) rfl
  have hd := dense_domain_testDeriv (𝕜 := 𝕜) (c := (-1 : 𝕜)) (k := 2)
    (isOpen_Ioo (a := a) (b := b)) rfl
  exact neumann_ne_friedrichs (𝕜 := 𝕜) hab
    ((h.eq_closure (isSelfAdjoint_neumann isOpen_Ioo rfl) (testDeriv_two_le' isOpen_Ioo rfl)).trans
      (hS.friedrichs_eq_closure hd h).symm)

end interval

end FriedrichsExamples
