/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Gauss
import Geomlib.Manifold.Riemannian.Rescale
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Closed manifolds with `Ric ≥ 0`: the unit sphere

* `riemannianEDist_ne_top`: the Riemannian distance of a connected manifold is finite.
* `MetricSpace.ofRiemannianMetric`: the Riemannian distance as a `MetricSpace`.
* `RicciNonneg.isClosedRicciNonneg`: a compact connected manifold with `Ric ≥ 0`, with this
  distance, satisfies `IsClosedRicciNonneg`.
* `isClosedRicciNonneg_sphere`: the unit sphere of dimension `n ≥ 1`.
-/

open Set Module Bundle Manifold
open scoped Manifold Topology ContDiff

noncomputable section

section general

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The Riemannian distance of a connected manifold is finite. -/
theorem riemannianEDist_ne_top [RegularSpace M] [PreconnectedSpace M] (x y : M) :
    riemannianEDist I x y ≠ ⊤ := by
  let _ : PseudoEMetricSpace M := .ofRiemannianMetric I M
  have h : Metric.eball x ⊤ = univ :=
    (Metric.isClopen_eball_top (x := x)).eq_univ ⟨x, by simp⟩
  have h1 : y ∈ Metric.eball x ⊤ := h ▸ mem_univ y
  rw [Metric.mem_eball'] at h1
  exact h1.ne

variable (M) in
/-- The Riemannian distance of a connected manifold, as a metric space with the given topology. -/
@[reducible] def MetricSpace.ofRiemannianMetric [T3Space M] [PreconnectedSpace M] :
    MetricSpace M :=
  letI : EMetricSpace M := .ofRiemannianMetric I M
  EMetricSpace.toMetricSpace fun x y => riemannianEDist_ne_top I x y

end general

/-- A compact connected manifold with a smooth metric with `Ric ≥ 0` is a closed manifold with
`Ric ≥ 0` in the sense of `IsClosedRicciNonneg`, for its Riemannian distance. -/
theorem RicciNonneg.isClosedRicciNonneg {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x] (h : RicciNonneg (𝓡 n) M) :
    @IsClosedRicciNonneg n M (MetricSpace.ofRiemannianMetric (𝓡 n) M) := by
  let _ : MetricSpace M := MetricSpace.ofRiemannianMetric (𝓡 n) M
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun _ _ => rfl⟩, h⟩

section sphere

open scoped MetricExamples

universe u

variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)]

theorem connectedSpace_sphere (hn : 0 < n) : ConnectedSpace (Metric.sphere (0 : V) 1) := by
  have h : finrank ℝ V = n + 1 := Fact.out
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ h
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← finrank_eq_rank, h]
  exact_mod_cast Nat.succ_lt_succ hn

theorem ricciNonneg_sphere (hn : 0 < n) : RicciNonneg (𝓡 n) (Metric.sphere (0 : V) 1) := by
  intro x v
  rw [ricciAt_sphere]
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (sub_nonneg.2 h) real_inner_self_nonneg

/-- **The unit sphere** of dimension `n ≥ 1`, with its Riemannian distance, satisfies
`IsClosedRicciNonneg n`. By `IsClosedRicciNonneg.exists_rescaled` there are such spheres of every
radius. -/
theorem isClosedRicciNonneg_sphere (hn : 0 < n) :
    haveI := connectedSpace_sphere V hn
    @IsClosedRicciNonneg n (Metric.sphere (0 : V) 1)
      (MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : V) 1)) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have := connectedSpace_sphere V hn
  exact (ricciNonneg_sphere V hn).isClosedRicciNonneg

example (hn : 0 < n) {c : ℝ} (hc : 0 < c) : ∃ (S : Type u) (_ : MetricSpace S),
    IsClosedRicciNonneg n S := by
  have := connectedSpace_sphere V hn
  let _ := MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : V) 1)
  obtain ⟨S, m, -, h, -⟩ := IsClosedRicciNonneg.exists_rescaled (isClosedRicciNonneg_sphere V hn) hc
  exact ⟨S, m, h⟩

end sphere

end
