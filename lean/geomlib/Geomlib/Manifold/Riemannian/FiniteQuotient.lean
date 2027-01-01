/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Descent
import Geomlib.Metric.FiniteQuotient

/-!
# The quotient of a Riemannian manifold by a finite group of isometries

`MetricQuotient.exists_isRiemannianManifold`: if a finite group acts on a Riemannian manifold
without fixed points, by smooth maps that preserve the metric and the distance, the space of orbits
with the distance of the orbits is a Riemannian manifold, and the projection is a local isometry.

`MetricQuotient.isClosedSectionalNonneg`: if the manifold is compact and connected with sectional
curvatures `≥ 0`, the quotient is a closed manifold with sectional curvatures `≥ 0`.
-/

open Set Filter Module Bundle Manifold Metric
open scoped Manifold Topology ContDiff

noncomputable section

/-- `M` with its metric is a closed connected smooth Riemannian manifold of dimension `n` with
sectional curvatures `≥ 0`. -/
def IsClosedSectionalNonneg (n : ℕ) (M : Type*) [MetricSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
    (_ : IsManifold (𝓡 n) ∞ M) (_ : RiemannianBundle fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsRiemannianManifold (𝓡 n) M), SectionalNonneg (𝓡 n) M

namespace MetricQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [Finite G] [MulAction G N] [IsIsometricSMul G N]

omit [ChartedSpace H N] in
theorem isLocalHomeomorph_mk (h : ∀ g : G, g ≠ 1 → ∀ x : N, g • x ≠ x) :
    IsLocalHomeomorph (mk G : N → MetricQuotient G N) :=
  isLocalHomeomorph_of_isometry_ball (isOpenMap_mk G N) fun x =>
    exists_isometry_ball fun g hg => h g hg x

variable [IsManifold I ∞ N] [BoundarylessManifold I N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]

/-- **The quotient of a Riemannian manifold by a finite group** that acts without fixed points, by
smooth maps that preserve the metric. -/
theorem exists_isRiemannianManifold (h : ∀ g : G, g ≠ 1 → ∀ x : N, g • x ≠ x)
    (hs : ∀ g : G, ContMDiff I I ∞ fun x : N => g • x)
    (hi : ∀ (g : G) (x : N) (u v : TangentSpace I x),
      (inner ℝ (mfderiv I I (fun x : N => g • x) x u)
      (mfderiv I I (fun x : N => g • x) x v) : ℝ) = inner ℝ u v) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] (L : E ≃L[ℝ] E') :
    ∃ (_ : ChartedSpace E' (MetricQuotient G N)) (_ : IsManifold 𝓘(ℝ, E') ∞ (MetricQuotient G N))
      (_ : RiemannianBundle fun y : MetricQuotient G N => TangentSpace 𝓘(ℝ, E') y)
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E'
        fun y : MetricQuotient G N => TangentSpace 𝓘(ℝ, E') y)
      (_ : IsRiemannianManifold 𝓘(ℝ, E') (MetricQuotient G N)),
      IsLocalRiemannianIsometry I 𝓘(ℝ, E') (mk G : N → MetricQuotient G N) := by
  refine (isLocalHomeomorph_mk h).exists_isRiemannianManifold mk_surjective ?_ L
    (fun x y => by simpa using lipschitzWith_mk G N x y) fun x y c hc => ?_
  · intro x y hxy
    obtain ⟨g, rfl⟩ := mk_eq_mk.1 hxy.symm
    exact ⟨fun x => g • x, rfl, hs g x, .of_forall fun z => mk_smul g z, hi g x⟩
  · obtain ⟨g, hg⟩ := exists_dist_mk_eq (G := G) x y
    refine ⟨x, g • y, rfl, mk_smul g y, ?_⟩
    rw [edist_dist, ← hg, ← edist_dist]
    exact hc.le

/-- The quotient of a compact connected manifold with sectional curvatures `≥ 0`. -/
theorem isClosedSectionalNonneg [CompactSpace N] [ConnectedSpace N] {n : ℕ} (hn : finrank ℝ E = n)
    (h : ∀ g : G, g ≠ 1 → ∀ x : N, g • x ≠ x) (hs : ∀ g : G, ContMDiff I I ∞ fun x : N => g • x)
    (hi : ∀ (g : G) (x : N) (u v : TangentSpace I x),
      (inner ℝ (mfderiv I I (fun x : N => g • x) x u)
      (mfderiv I I (fun x : N => g • x) x v) : ℝ) = inner ℝ u v) (hR : SectionalNonneg I N) :
    IsClosedSectionalNonneg n (MetricQuotient G N) := by
  obtain ⟨i1, i2, i3, i4, i5, h3⟩ := exists_isRiemannianManifold h hs hi
    (ContinuousLinearEquiv.ofFinrankEq (by simp [hn]) : E ≃L[ℝ] EuclideanSpace ℝ (Fin n))
  exact ⟨inferInstance, inferInstance, i1, i2, i3, i4, i5,
    (h3.sectionalNonneg_iff mk_surjective).2 hR⟩

end MetricQuotient
