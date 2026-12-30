/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.DirichletLaplacian
import Geomlib.Operators.FriedrichsExamples
import Geomlib.Sobolev.Hardy

/-!
# Examples for the condition of Dirichlet

* On the line the operators of `Geomlib.Operators.FirstOrderDirichlet` and
  `Geomlib.Operators.DirichletLaplacian` are the operators `d/dx` and `-d²/dx²` on test functions
  of `Geomlib.Operators.FriedrichsExamples` (`testDeriv_eq_testOpOn`,
  `testDeriv_two_eq_testLaplacian`).
* So for `n ≥ 1` the function `sin (n π (x - a) / (b - a))` is an eigenfunction of the Friedrichs
  extension of `-Δ` in the interval `(a, b)`, for the eigenvalue `(n π / (b - a))²`
  (`exists_sin_mem_eigenspace_testLaplacian`).
* On the whole space there is no condition: the domain of the closed gradient is `H¹(E)`
  (`mem_domain_dirichletOp_grad_univ_iff`).
* Let `U` be any open set in dimension at least `3`, for example a set with `0 ∈ U` or `0 ∈ ∂U`. If
  `u` is in the domain of the closed gradient with the condition of Dirichlet, then `u / |x|` is
  square integrable (`memLp_inv_norm_smul`).
* In a ball there is a Hilbert basis of eigenfunctions (`exists_hilbertBasis_ball`). Here the
  hypotheses of the general theorem hold.
* In the slab `|⟪e, x⟫| < R`, which is not bounded if the dimension is at least `2`, the inequality
  `‖u‖ ≤ 2 R ‖∇ u‖` holds (`norm_le_slab`).
-/

open Filter Topology MeasureTheory Set Laplacian
open scoped LinearPMap InnerProductSpace ContDiff ENNReal NNReal Real

namespace DirichletExamples

open FriedrichsExamples FirstOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The line -/

section line

variable {U : Set ℝ} {μ : Measure ℝ}

private theorem isTest_iff {φ : ℝ → 𝕜} : IsTest U φ ↔
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- On the line the general construction gives the operator `d/dx` on the test functions. -/
theorem testDeriv_eq_testOpOn (hU : IsOpen U) (hμ : μ = volume.restrict U) :
    testDeriv 𝕜 U μ 1 1 = (derivOp 𝕜).testOpOn U μ := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext ?_)
  rintro ⟨u, w⟩
  rw [mem_graph_testDeriv_iff hU hμ, mem_graph_testOpOn_iff hU hμ]
  simp only [isTest_iff, and_assoc, iteratedDeriv_one, one_smul, derivOp_apply]

/-- On the line `-Δ` on the test functions is the operator `-d²/dx²`. -/
theorem testDeriv_two_eq_testLaplacian (hU : IsOpen U) (hμ : μ = volume.restrict U) :
    testDeriv 𝕜 U μ (-1) 2 = testLaplacian 𝕜 𝕜 U μ := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext ?_)
  rintro ⟨u, w⟩
  rw [mem_graph_testDeriv_iff hU hμ, mem_graph_testLaplacian_iff hU hμ]
  have h (φ : ℝ → 𝕜) : (-1 : 𝕜) • iteratedDeriv 2 φ = -Δ φ := by
    funext x
    rw [neg_one_smul, Pi.neg_apply, Pi.neg_apply, InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  simp only [isTest_iff, and_assoc, h]

/-- **The eigenfunctions on an interval.** The function `sin (n π (x - a) / (b - a))` is in the
eigenspace of the Friedrichs extension of `-Δ` on `(a, b)` for the number `(n π / (b - a))²`. For
`n ≥ 1` it is not zero, so it is an eigenvector. -/
theorem exists_sin_mem_eigenspace_testLaplacian {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ u ∈ (isSemibounded_testLaplacian (𝕜 := 𝕜) (F := 𝕜) (μ := volume)
      (isOpen_Ioo (a := a) (b := b)) rfl).friedrichs.eigenspace (((n * π / (b - a)) ^ 2 : ℝ) : 𝕜),
        (n ≠ 0 → u ≠ 0) ∧
          u =ᵐ[volume.restrict (Ioo a b)] fun x => (Real.sin (n * π / (b - a) * (x - a)) : 𝕜) := by
  have h := exists_sin_mem_eigenspace (𝕜 := 𝕜) hab n
  have h1 := testDeriv_two_eq_testLaplacian (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b)) rfl
  have h2 (S : Lp 𝕜 2 (volume.restrict (Ioo a b)) →ₗ.[𝕜] Lp 𝕜 2 (volume.restrict (Ioo a b)))
      (hS : S.IsSemibounded) (h3 : testDeriv 𝕜 (Ioo a b) (volume.restrict (Ioo a b)) (-1) 2 = S) :
      (isSemibounded_testDeriv_two (𝕜 := 𝕜) (isOpen_Ioo (a := a) (b := b)) rfl).friedrichs =
        hS.friedrichs := by
    subst h3
    rfl
  rw [h2 _ (isSemibounded_testLaplacian (μ := volume) isOpen_Ioo rfl) h1] at h
  obtain ⟨u, hu, hu'⟩ := h
  exact ⟨u, hu, fun hn => ne_zero_of_ae_eq_sin hab hn hu', hu'⟩

end line

/-! ### Open sets in a Euclidean space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Laplace operator in a ball**, with the condition of Dirichlet: there is a Hilbert basis
of eigenvectors, and the eigenvalues are positive and tend to infinity. -/
theorem exists_hilbertBasis_ball [Nontrivial E] (x : E) (r : ℝ) :
    ∃ (κ : Type) (v : HilbertBasis κ 𝕜 (Lp 𝕜 2 (volume.restrict (Metric.ball x r)))) (l : κ → ℝ),
      (∀ k, v k ∈ (isSemibounded_testLaplacian (𝕜 := 𝕜) (F := 𝕜) (μ := volume)
        (Metric.isOpen_ball (x := x) (ε := r)) rfl).friedrichs.eigenspace (l k : 𝕜)) ∧
        (∀ k, 0 < l k) ∧ Tendsto l cofinite atTop :=
  exists_hilbertBasis_friedrichs_testLaplacian Metric.isOpen_ball rfl Metric.isBounded_ball

/-- **The inequality of Poincaré in a slab** `|⟪b i, x⟫| < R`. -/
theorem norm_le_slab {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (i : ι) {R : ℝ}
    (hR : 0 ≤ R)
    (u : ((grad 𝕜 𝕜 b).dirichletOp {x | |⟪b i, x⟫_ℝ| < R}
      (volume.restrict {x | |⟪b i, x⟫_ℝ| < R})).domain) :
    ‖(u : Lp 𝕜 2 (volume.restrict {x | |⟪b i, x⟫_ℝ| < R}))‖ ≤ 2 * R *
      ‖(grad 𝕜 𝕜 b).dirichletOp _ (volume.restrict {x | |⟪b i, x⟫_ℝ| < R}) u‖ := by
  have hU : IsOpen {x | |⟪b i, x⟫_ℝ| < R} := isOpen_lt (by fun_prop) continuous_const
  exact norm_le_dirichletOp_grad b hU rfl i (c := 0) hR
    (fun x (hx : |⟪b i, x⟫_ℝ| < R) => by rw [sub_zero]; exact hx.le) u

/-- On the whole space the condition of Dirichlet is no condition: the domain of the closed gradient
is `H¹(E)`. -/
theorem mem_domain_dirichletOp_grad_univ_iff {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : Lp 𝕜 2 (volume : Measure E)} :
    u ∈ ((grad 𝕜 𝕜 b).dirichletOp univ volume).domain ↔ ∃ u', MemH1 u u' volume := by
  rw [dirichletOp_univ, mem_domain_closedOp_grad_iff]

/-- **Hardy's inequality for the condition of Dirichlet**: if `u` is in the domain of the closed
gradient on an open set `U` in dimension at least `3`, then `u / |x|` is square integrable on `U`.
There is no condition on `U`; the point `0` can be in `U` or on the boundary. -/
theorem memLp_inv_norm_smul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hn : 2 < Module.finrank ℝ E) {U : Set E} (hU : IsOpen U)
    {u : Lp 𝕜 2 (volume.restrict U)}
    (hu : u ∈ ((grad 𝕜 𝕜 b).dirichletOp U (volume.restrict U)).domain) :
    MemLp (fun x => ‖x‖⁻¹ • u x) 2 (volume.restrict U) := by
  let _ := InnerProductSpace.restrictReal 𝕜 𝕜
  obtain ⟨u', h⟩ := exists_memH1_extendZero b hU hu
  have h1 : MemLp (fun x => ‖x‖⁻¹ • Lp.extendZero 𝕜 hU.measurableSet u x) 2 volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((h.hardy hn).trans_lt ?_)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.memLp_deriv.eLpNorm_lt_top
  refine (h1.restrict U).ae_eq ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_extendZero (𝕜 := 𝕜) hU.measurableSet u),
    ae_restrict_mem hU.measurableSet] with x hx hx'
  rw [hx, indicator_of_mem hx']

end DirichletExamples
