/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Construct
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Every manifold has a Riemannian metric

* `Bundle.ContMDiffRiemannianMetric.nonempty`: **a smooth Hausdorff manifold that is a countable
  union of compact sets has a smooth Riemannian metric.** The manifold may have a boundary.
* `exists_riemannianMetric_isContDiffMetric`: the same with the class `IsContDiffMetric` of this
  library, for the instance `⟨g⟩` of `RiemannianBundle`.

In a chart there is the metric of the model space. The positive definite symmetric forms are a
convex set, so a partition of unity gives a metric on the whole manifold.
-/

open Set Filter Module Bundle Bornology
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Every smooth manifold has a smooth Riemannian metric**, if it is a Hausdorff space and a
countable union of compact sets. -/
theorem Bundle.ContMDiffRiemannianMetric.nonempty :
    Nonempty (ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) := by
  let t (x : M) : Set (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    {b | (∀ v w, b v w = b w v) ∧ ∀ v, v ≠ 0 → 0 < b v v}
  have ht (x : M) : Convex ℝ (t x) := by
    refine convex_iff_forall_pos.2 fun b hb c hc r s hr hs _ => ⟨fun v w => ?_, fun v hv => ?_⟩
    · change r * b v w + s * c v w = r * b w v + s * c w v
      rw [hb.1, hc.1]
    · exact add_pos (mul_pos hr (hb.2 v hv)) (mul_pos hs (hc.2 v hv))
  -- the metric of the model space in the chart at `x₀`
  let f (x₀ : M) : M → EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean ∘ extChartAt I x₀
  have hf (x₀ x : M) (hx : x ∈ (chartAt H x₀).source) : ContMDiffAt I 𝓘(ℝ, _) ∞ (f x₀) x :=
    (toEuclidean (E := E)).contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)
  let D (x₀ x : M) : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := mfderiv I 𝓘(ℝ, _) (f x₀) x
  have hD (x₀ x : M) (hx : x ∈ (chartAt H x₀).source) (v : E) (h : D x₀ x v = 0) : v = 0 := by
    have h1 := ((toEuclidean (E := E)).hasFDerivAt.hasMFDerivAt.comp x
      ((contMDiffAt_extChartAt' (I := I) (n := 1) hx).mdifferentiableAt one_ne_zero).hasMFDerivAt)
    have h2 : toEuclidean (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x v : E) = 0 :=
      (congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) => L v) h1.mfderiv).symm.trans
        h
    exact (isInvertible_mfderiv_extChartAt (I := I)
      (by rwa [extChartAt_source] : x ∈ (extChartAt I x₀).source)).injective
        ((toEuclidean.map_eq_zero_iff.1 h2).trans (map_zero _).symm)
  let b (x₀ x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin (finrank ℝ E)))).bilinearComp (D x₀ x) (D x₀ x)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
    (F_fiber := E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) t ht fun x₀ =>
      ⟨_, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀), b x₀,
        fun x hx => (contMDiffAt_bilinearComp_mfderiv (hf x₀ x hx) le_rfl
          contMDiffAt_const).contMDiffWithinAt,
        fun x hx => ⟨fun v w => real_inner_comm (D x₀ x w) (D x₀ x v),
          fun v hv => real_inner_self_pos.2 fun h => hv (hD x₀ x hx v h)⟩⟩
  exact ⟨{ inner := s
           symm := fun x => (hs x).1
           pos := fun x => (hs x).2
           isVonNBounded := fun x =>
            ContinuousLinearMap.isVonNBounded_of_pos (E := E) (s x) (hs x).2
           contMDiff := s.contMDiff }⟩

/-- **Every smooth manifold has a smooth Riemannian metric**, if it is a Hausdorff space and a
countable union of compact sets: there is a metric `g` on the tangent spaces that is of class `C^∞`
in every smooth chart. -/
theorem exists_riemannianMetric_isContDiffMetric :
    ∃ g : RiemannianMetric (fun x : M => TangentSpace I x),
      letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩
      IsContDiffMetric I M ∞ ∧ IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
  obtain ⟨g⟩ := ContMDiffRiemannianMetric.nonempty I M
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ⟨g.toRiemannianMetric, isContDiffMetric_of_isContMDiffRiemannianBundle le_rfl,
    g.isContinuousRiemannianBundle⟩
