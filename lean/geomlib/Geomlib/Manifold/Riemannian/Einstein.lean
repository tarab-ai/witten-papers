/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Curvature

/-!
# Closed Einstein manifolds, seen from the metric space

Context (true and complete): pure mathematics, Riemannian geometry.

A metric that comes from a Riemannian metric determines the smooth structure and the Riemannian
metric (Palais), so the existence statements below do not depend on a choice.

## Main definitions

* `HasRiemannianStructure n M P`: the metric space `M` is a Riemannian manifold of dimension `n`
  with the property `P`.
* `IsClosedEinstein n c M`: `M` is a closed connected Riemannian manifold with `Ric = c g`.
* `IsClosedRicciFlat n M`: the same with `Ric = 0`.

## Main statements

* `IsClosedEinstein.isClosedRicciNonneg`: for `c ≥ 0` these are closed manifolds with `Ric ≥ 0`.
* `isClosedRicciFlat_iff`: `Ric = 0` in the sense of `RicciFlat`.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff

noncomputable section

/-- A property `P` of the Riemannian manifold behind a metric space. -/
def HasRiemannianStructure (n : ℕ) (M : Type*) [MetricSpace M]
    (P : ∀ [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
      [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        fun x : M => TangentSpace (𝓡 n) x], Prop) : Prop :=
  ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
    (_ : RiemannianBundle fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x), IsRiemannianManifold (𝓡 n) M ∧ P

/-- `M` with its metric is a closed connected smooth Riemannian manifold of dimension `n` with
`Ric = c g`. -/
def IsClosedEinstein (n : ℕ) (c : ℝ) (M : Type*) [MetricSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
    (_ : IsManifold (𝓡 n) ∞ M) (_ : RiemannianBundle fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsRiemannianManifold (𝓡 n) M), ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      ricciAt (𝓡 n) x u v = c * inner ℝ u v

/-- Closed Ricci-flat manifolds. -/
abbrev IsClosedRicciFlat (n : ℕ) (M : Type*) [MetricSpace M] : Prop := IsClosedEinstein n 0 M

theorem isClosedRicciFlat_iff {n : ℕ} {M : Type*} [MetricSpace M] :
    IsClosedRicciFlat n M ↔ CompactSpace M ∧ ConnectedSpace M ∧
      HasRiemannianStructure n M (RicciFlat (𝓡 n) M) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  rw [exists_prop]
  refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun u =>
    forall_congr' fun v => ?_
  rw [zero_mul]

/-- A closed Einstein manifold with `c ≥ 0` has `Ric ≥ 0`. -/
theorem IsClosedEinstein.isClosedRicciNonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {M : Type*}
    [MetricSpace M] (h : IsClosedEinstein n c M) : IsClosedRicciNonneg n M := by
  obtain ⟨h1, h2, i1, i2, i3, i4, i5, h3⟩ := h
  refine ⟨h1, h2, i1, i2, i3, i4, i5, fun x v => ?_⟩
  rw [h3]
  exact mul_nonneg hc real_inner_self_nonneg
