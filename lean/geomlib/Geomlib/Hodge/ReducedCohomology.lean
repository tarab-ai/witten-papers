/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.L2Cohomology

/-!
# Reduced `L²` cohomology

The reduced `L²` cohomology of an open set in a Riemannian manifold is the space of the closed forms
in `L²` modulo the closure of the exact ones. By the decomposition of Hodge and Kodaira every class
contains exactly one harmonic form. So the reduced cohomology is zero in degree `n`, that is, every
closed form in `L²` is a limit of forms `d u`, `u` and `d u` in `L²`, if and only if there is no
harmonic form of degree `n` except zero.

Here "harmonic" is meant in the sense of `LpForm.harmonic`: `h` is closed and in the kernel of the
adjoint of the maximal operator `d`. This contains a condition at the boundary, if the manifold is
not complete: on the interval `(-1, 1)` the reduced cohomology is zero in degree 1, but `dx` is
closed and weakly coclosed (`HodgeExamples.dt_notMem_harmonic`). In the other direction, if every
closed and weakly coclosed form in `L²` is zero, then the reduced cohomology is zero on every
manifold, complete or not.

## Main results

* `LpForm.l2Closed_eq_topologicalClosure_l2Exact_iff`: the reduced cohomology is zero if and only if
  `LpForm.harmonic` is zero.
* `LpForm.l2Closed_eq_topologicalClosure_l2Exact_of_closedCoclosed`: it is zero in degree `n + 1`
  if there is no form in `L²` which is closed and weakly coclosed, except zero.
* `LpForm.exists_l2Exact_norm_sub_le`: the same in terms of approximation.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [BorelSpace M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {μ : Measure M} {O : Set M} {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

namespace LpForm

/-- **The reduced `L²` cohomology is zero if and only if there is no harmonic form except zero**:
every closed form in `L²` is a limit of exact ones if and only if `LpForm.harmonic` is zero. -/
theorem l2Closed_eq_topologicalClosure_l2Exact_iff (hμ : IsLocallyHaarOn I O μ) (n : ℕ) :
    l2Closed I F μ O 𝕜 n = (l2Exact I F μ O 𝕜 n).topologicalClosure ↔
      harmonic I F μ O 𝕜 n = ⊥ := by
  refine ⟨fun h => ?_, fun h => by rw [← harmonic_sup_l2Exact hμ, h, bot_sup_eq]⟩
  have h1 : harmonic I F μ O 𝕜 n ≤ (l2Exact I F μ O 𝕜 n).topologicalClosure :=
    ((harmonic_eq_l2Closed_inf hμ n).le.trans inf_le_left).trans h.le
  have h2 : harmonic I F μ O 𝕜 n ≤ (l2Exact I F μ O 𝕜 n)ᗮ :=
    (harmonic_eq_l2Closed_inf hμ n).le.trans inf_le_right
  rw [← Submodule.orthogonal_closure] at h2
  exact eq_bot_iff.2 ((le_inf h1 h2).trans (Submodule.inf_orthogonal_eq_bot _).le)

/-- **If there is no closed and weakly coclosed form in `L²` except zero, then every closed form in
`L²` is a limit of exact ones.** The manifold need not be complete. The converse is true if it is
complete (`LpForm.closedCoclosed_eq_harmonic`), and not in general. -/
theorem l2Closed_eq_topologicalClosure_l2Exact_of_closedCoclosed (hμ : IsLocallyHaarOn I O μ)
    (h : closedCoclosed I F n μ O 𝕜 = ⊥) :
    l2Closed I F μ O 𝕜 (n + 1) = (l2Exact I F μ O 𝕜 (n + 1)).topologicalClosure :=
  (l2Closed_eq_topologicalClosure_l2Exact_iff hμ _).2
    (eq_bot_iff.2 ((harmonic_le_closedCoclosed hμ).trans h.le))

/-- If there is no harmonic form except zero, every closed form in `L²` can be approximated by exact
ones. -/
theorem exists_l2Exact_norm_sub_le (hμ : IsLocallyHaarOn I O μ) (h : harmonic I F μ O 𝕜 n = ⊥)
    {u : LpForm I F n 2 μ} (hu : u ∈ l2Closed I F μ O 𝕜 n) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ l2Exact I F μ O 𝕜 n, ‖u - v‖ ≤ ε := by
  rw [(l2Closed_eq_topologicalClosure_l2Exact_iff hμ n).2 h, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe] at hu
  obtain ⟨v, hv, h1⟩ := Metric.mem_closure_iff.1 hu ε hε
  exact ⟨v, hv, by rw [← dist_eq_norm]; exact h1.le⟩

end LpForm
