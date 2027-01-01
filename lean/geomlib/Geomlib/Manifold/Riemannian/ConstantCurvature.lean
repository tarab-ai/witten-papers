/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ClosedExamples
import Geomlib.Manifold.Riemannian.Einstein
import Geomlib.Manifold.Riemannian.EinsteinCurvature
import Geomlib.Manifold.Riemannian.LocalIsometry
import Geomlib.Manifold.Riemannian.NearlyKaehler

/-!
# Closed manifolds of constant curvature `1`

* `IsClosedConstantCurvature n M`: the metric space `M` is a closed connected Riemannian manifold of
  dimension `n` with all sectional curvatures equal to `1`.
* `isClosedConstantCurvature_sphere`: the unit sphere of dimension `n ≥ 1`.
* `isClosedConstantCurvature_iff`: the same with `HasCurvatureOne`; `isClosedEinstein_iff_linkRicci`
  is the corresponding statement for `Ric = n - 1`.
* `HasCurvatureOne.hasLinkRicci`: curvature `1` implies `Ric = n - 1`.
* `HasLinkRicci.hasCurvatureOne`: the converse in dimension 3.
* `IsLocalRiemannianIsometry.hasCurvatureOne_iff`: the curvature is the same for a manifold and its
  image under a local isometry.
-/

open Set Module Bundle Manifold
open scoped Manifold ContDiff

noncomputable section

/-- `M` is a closed Riemannian manifold with all sectional curvatures equal to `1`. -/
def IsClosedConstantCurvature (n : ℕ) (M : Type*) [MetricSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
    (_ : IsManifold (𝓡 n) ∞ M) (_ : RiemannianBundle fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x)
    (_ : IsRiemannianManifold (𝓡 n) M), ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      riemannAt (𝓡 n) x ![u, v, u, v] = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2

/-- A compact connected manifold with sectional curvature `1`, with the Riemannian distance. -/
theorem isClosedConstantCurvature_ofRiemannianMetric {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x] (h : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
        riemannAt (𝓡 n) x ![u, v, u, v] = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) :
    @IsClosedConstantCurvature n M (MetricSpace.ofRiemannianMetric (𝓡 n) M) := by
  let _ : MetricSpace M := MetricSpace.ofRiemannianMetric (𝓡 n) M
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun _ _ => rfl⟩, h⟩

open scoped MetricExamples

/-- The sectional curvatures of the unit sphere are `1`. -/
theorem riemannAt_sphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} [Fact (finrank ℝ V = n + 1)] (x : Metric.sphere (0 : V) 1)
    (u v : TangentSpace (𝓡 n) x) :
    riemannAt (𝓡 n) x ![u, v, u, v] = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have h1 : riemannAt (𝓡 n) x ![u, v, u, v] = inner ℝ (curvatureAt (𝓡 n) x u v v) u := rfl
  rw [h1, curvatureAt_sphere, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]
  ring

/-- **The unit sphere** of dimension `n ≥ 1`, with its Riemannian distance. -/
theorem isClosedConstantCurvature_sphere (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} [Fact (finrank ℝ V = n + 1)] (hn : 0 < n) :
    haveI := connectedSpace_sphere V hn
    @IsClosedConstantCurvature n (Metric.sphere (0 : V) 1)
      (MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : V) 1)) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have := connectedSpace_sphere V hn
  exact isClosedConstantCurvature_ofRiemannianMetric riemannAt_sphere

/-! ### The conditions `HasCurvatureOne` and `HasLinkRicci` -/

theorem isClosedConstantCurvature_iff {n : ℕ} {M : Type*} [MetricSpace M] :
    IsClosedConstantCurvature n M ↔ CompactSpace M ∧ ConnectedSpace M ∧
      HasRiemannianStructure n M (HasCurvatureOne n M) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  rw [exists_prop]
  rfl

theorem isClosedEinstein_iff_linkRicci {n : ℕ} {M : Type*} [MetricSpace M] :
    IsClosedEinstein n (n - 1) M ↔ CompactSpace M ∧ ConnectedSpace M ∧
      HasRiemannianStructure n M (HasLinkRicci n M) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  rw [exists_prop]
  rfl

section conditions

variable {n : ℕ} {Z : Type*} [MetricSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
  [IsManifold (𝓡 n) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x]

/-- The Ricci tensor is the sum of the curvatures of the planes through a vector. -/
theorem HasCurvatureOne.ricciAt_self (h : HasCurvatureOne n Z) (x : Z)
    (v : TangentSpace (𝓡 n) x) : ricciAt (𝓡 n) x v v = (n - 1 : ℝ) * inner ℝ v v := by
  have hd : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  have h1 : ∀ i, inner ℝ (curvatureAt (𝓡 n) x (b i) v v) (b i) = ‖v‖ ^ 2 - inner ℝ (b i) v ^ 2 :=
    fun i => by
      refine (h x (b i) v).trans ?_
      rw [b.orthonormal.1, one_pow, one_mul]
  rw [ricciAt, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b.sum_sq_inner_right,
    real_inner_self_eq_norm_sq, show (finrank ℝ (TangentSpace (𝓡 n) x) : ℝ) = n from
      congrArg Nat.cast hd]
  ring

/-- **Curvature `1` implies `Ric = n - 1`.** -/
theorem HasCurvatureOne.hasLinkRicci (h : HasCurvatureOne n Z) : HasLinkRicci n Z := by
  intro x u v
  have h1 := h.ricciAt_self x (u + v)
  have h3 : ricciAt (𝓡 n) x (u + v) (u + v) = ricciAt (𝓡 n) x u u + ricciAt (𝓡 n) x v u +
      (ricciAt (𝓡 n) x u v + ricciAt (𝓡 n) x v v) := by
    simp only [ricciAt, curvatureAt_add_middle, curvatureAt_add_right, inner_add_left,
      Finset.sum_add_distrib]
  have h2 : ricciAt (𝓡 n) x v u = ricciAt (𝓡 n) x u v := Finset.sum_congr rfl fun i _ =>
    riemannAt_pair_symm x (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x) i) u
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x) i) v
  rw [h3, h2, h.ricciAt_self, h.ricciAt_self, inner_add_right, inner_add_left,
    inner_add_left, real_inner_comm u v] at h1
  linarith

/-- The curvature is the same for a manifold and for its image under a local isometry. -/
theorem IsLocalRiemannianIsometry.hasCurvatureOne_iff {N : Type*} [MetricSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [RiemannianBundle fun x : N => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : N => TangentSpace (𝓡 n) x] {q : N → Z}
    (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) (hs : Function.Surjective q) :
    HasCurvatureOne n Z ↔ HasCurvatureOne n N := by
  have h1 : ∀ (x : N) (u v : TangentSpace (𝓡 n) x), riemannAt (𝓡 n) (q x)
      ![mfderiv (𝓡 n) (𝓡 n) q x u, mfderiv (𝓡 n) (𝓡 n) q x v, mfderiv (𝓡 n) (𝓡 n) q x u,
        mfderiv (𝓡 n) (𝓡 n) q x v] = riemannAt (𝓡 n) x ![u, v, u, v] := fun x u v => by
    simp only [riemannAt, Matrix.cons_val, hq.curvatureAt_eq, hq.inner_eq]
  refine ⟨fun h x u v => ?_, fun h y u v => ?_⟩
  · rw [← h1, h, hq.norm_mfderiv, hq.norm_mfderiv, hq.inner_eq]
  · obtain ⟨x, rfl⟩ := hs y
    obtain ⟨u, rfl⟩ := hq.surjective_mfderiv x u
    obtain ⟨v, rfl⟩ := hq.surjective_mfderiv x v
    rw [h1, h, hq.norm_mfderiv, hq.norm_mfderiv, hq.inner_eq]

end conditions

/-- A 3-manifold with `Ric = 2` has constant curvature `1`. -/
theorem HasLinkRicci.hasCurvatureOne {Z : Type*} [MetricSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold (𝓡 3) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 3) x]
    [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      fun x : Z => TangentSpace (𝓡 3) x] (h : HasLinkRicci 3 Z) : HasCurvatureOne 3 Z := by
  intro x u v
  obtain ⟨b, α, β, γ, rfl, rfl⟩ := exists_orthonormalBasis_pair (I := 𝓡 3) (m := 1)
    finrank_euclideanSpace_fin u v
  rw [riemannAt_eq_mul_curvatureArray]
  have h1 : ∀ j, ∑ i, curvatureArray b i j i j = 2 := fun j => by
    rw [sum_curvatureArray_trace, h, real_inner_self_eq_norm_sq, b.orthonormal.1]
    norm_num
  have l : ∀ i j k l, curvatureArray b j i k l = -curvatureArray b i j k l := fun i j k l =>
    riemannAt_swap_left x (b i) (b j) (b k) (b l)
  have r : ∀ i j k l, curvatureArray b i j l k = -curvatureArray b i j k l := fun i j k l =>
    riemannAt_swap_right x (b i) (b j) (b k) (b l)
  have e0 := (Fin.sum_univ_three _).symm.trans (h1 0)
  have e1 := (Fin.sum_univ_three _).symm.trans (h1 1)
  have e2 := (Fin.sum_univ_three _).symm.trans (h1 2)
  have h2 : curvatureArray b 0 1 0 1 = 1 := by
    linarith [l 0 0 0 0, l 1 1 1 1, l 2 2 2 2, l 0 1 1 0, r 0 1 0 1, l 0 2 2 0, r 0 2 0 2,
      l 1 2 2 1, r 1 2 1 2]
  rw [h2, mul_one]

end
