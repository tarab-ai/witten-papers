/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Descent
import Geomlib.Manifold.Riemannian.HausdorffVolume

/-!
# A Riemannian manifold with another model space

The model space of a product of manifolds is the product of the two model spaces, and not `ℝⁿ`. Here
we give the same metric space charts in any other vector space of the same dimension.

## Main statements

* `IsRiemannianManifold.exists_changeModel`: **change of the model space**. The distance stays the
  same, and the identity is a smooth isometry from the new charts to the old ones and back, so that
  `IsLocalRiemannianIsometry` transports the curvature.
* `vol_eq_riemannianVolume_of_finrank`: the volume that is defined by the distance is the Riemannian
  volume, for every model space of dimension `n`.
-/

open Set Filter Module Bundle MeasureTheory MetricMeasure
open scoped Manifold Topology ContDiff

noncomputable section

/-- **Change of the model space** of a Riemannian manifold. -/
theorem IsRiemannianManifold.exists_changeModel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (N : Type*) [PseudoEMetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [BoundarylessManifold I N]
    [RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (L : E ≃L[ℝ] E') :
    ∃ (_ : ChartedSpace E' N) (_ : IsManifold 𝓘(ℝ, E') ∞ N)
      (_ : RiemannianBundle fun y : N => TangentSpace 𝓘(ℝ, E') y)
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' fun y : N => TangentSpace 𝓘(ℝ, E') y)
      (_ : IsRiemannianManifold 𝓘(ℝ, E') N),
        IsLocalRiemannianIsometry 𝓘(ℝ, E') I (id : N → N) ∧
          IsLocalRiemannianIsometry I 𝓘(ℝ, E') (id : N → N) := by
  have hq : IsLocalHomeomorph (id : N → N) := (Homeomorph.refl N).isLocalHomeomorph
  have hσ : HasIsometricTransitions I (id : N → N) := fun x y hxy => by
    obtain rfl : x = y := hxy
    refine ⟨id, rfl, contMDiffAt_id, .rfl, fun u v => ?_⟩
    rw [mfderiv_id]
    rfl
  obtain ⟨i1, i2, i3, i4, h1, h2⟩ := hq.exists_riemannianMetric Function.surjective_id hσ L
  -- the identity is smooth in the other direction too
  have h3 : ContMDiff 𝓘(ℝ, E') I ∞ (id : N → N) := fun x => by
    refine (h2 x).congr_of_eventuallyEq ?_
    filter_upwards [(hq.localInverseAt x).open_source.mem_nhds
      hq.apply_self_mem_localInverseAt_source] with z hz
    exact (hq.apply_localInverseAt_of_mem hz).symm
  have := IsManifold.of_le (I := I) (M := N) (m := 1) (n := ∞) (by simp)
  have := IsManifold.of_le (I := 𝓘(ℝ, E')) (M := N) (m := 1) (n := ∞) (by simp)
  have h4 : IsRiemannianManifold 𝓘(ℝ, E') N :=
    h1.isRiemannianManifold Function.surjective_id
      (fun x => ⟨id, rfl, (h3 x).of_le (by simp), .of_forall fun y => rfl⟩) (fun x y => le_rfl)
      fun x y c hc => ⟨x, y, rfl, rfl, hc.le⟩
  refine ⟨i1, i2, i3, i4, h4, ⟨h3, ?_, ?_⟩, h1⟩
  all_goals
    intro x
    have k1 := mfderiv_comp x (h1.mdifferentiableAt x) ((h3 x).mdifferentiableAt (by simp))
    have k2 := mfderiv_comp x ((h3 x).mdifferentiableAt (by simp)) (h1.mdifferentiableAt x)
    rw [Function.id_comp, mfderiv_id] at k1 k2
  · exact ContinuousLinearMap.IsInvertible.of_inverse k2.symm k1.symm
  · intro u v
    refine (h1.inner_eq x _ _).symm.trans ?_
    have k3 : ∀ u : TangentSpace 𝓘(ℝ, E') x, mfderiv I 𝓘(ℝ, E') (id : N → N) x
        (mfderiv 𝓘(ℝ, E') I (id : N → N) x u) = u := fun u =>
      congrArg (fun A : E' →L[ℝ] E' => A u) k1.symm
    exact congrArg₂ (fun a b : TangentSpace 𝓘(ℝ, E') x => (inner ℝ a b : ℝ)) (k3 u) (k3 v)

/-- **The volume that is defined by the distance is the Riemannian volume**, for every model space
of dimension `n`. -/
theorem vol_eq_riemannianVolume_of_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (N : Type*) [MetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [BoundarylessManifold I N]
    [RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] {n : ℕ} (hn : finrank ℝ E = n) :
    vol n N = riemannianVolume I N := by
  have hd : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  obtain ⟨i1, i2, i3, i4, i5, h1, h2⟩ := IsRiemannianManifold.exists_changeModel I N
    (ContinuousLinearEquiv.ofFinrankEq hd)
  let f : N ≃ₘ^∞⟮𝓡 n, I⟯ N :=
    { Equiv.refl N with contMDiff_toFun := h1.contMDiff, contMDiff_invFun := h2.contMDiff }
  have h3 := map_riemannianVolume f fun x v => by
    rw [@norm_eq_sqrt_real_inner _ _ _, @norm_eq_sqrt_real_inner _ _ _]
    exact congrArg Real.sqrt (h1.inner_eq x v v)
  rw [vol_eq_riemannianVolume, ← h3]
  exact Measure.map_id.symm

end
