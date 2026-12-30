/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.Space
import Geomlib.Manifold.Star.Sphere

/-!
# Oriented measurable frames

On an oriented manifold of positive dimension there is a measurable orthonormal frame which is
oriented at every point. In such a frame the star operator on forms is the same linear map at all
points: the star operator of the Euclidean space.

In dimension `0` the theorem is false: an orientation is then a choice of a sign at every point, and
there is only one frame.

## Main statements

* `IsOrientationOn.exists_measurableFrame`: the oriented frame.
* `MeasurableFrame.inFrame_formStar`: the star operator in an oriented frame.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] [MeasurableSpace M]
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}

/-- A Euclidean space of positive dimension has a linear isometry with determinant `-1`. -/
theorem exists_linearIsometryEquiv_det_neg (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (h : 0 < finrank ℝ V) :
    ∃ R : V ≃ₗᵢ[ℝ] V, LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) = -1 := by
  have := finrank_pos_iff.1 h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_⟩
  refine (Submodule.det_reflection (K := (ℝ ∙ v)ᗮ)).trans ?_
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]

/-- The set of the points where the frame is oriented is measurable. -/
theorem MeasurableFrame.measurableSet_orientation_eq [BorelSpace M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [SecondCountableTopology M] (L : MeasurableFrame I M)
    (ho : IsOrientationOn I o univ)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E))) :
    MeasurableSet {x : M | Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x} := by
  -- one chart is enough
  suffices h : ∀ (e : OpenPartialHomeomorph M E), IsSmoothChart I e →
      MeasurableSet ({x : M | Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x} ∩ e.source) by
    obtain ⟨t, ht, hcov⟩ := exists_countable_cover_interiorChartAt I (M := M)
    have h1 := MeasurableSet.biUnion ht fun p _ => h _ (isSmoothChart_interiorChartAt (I := I) p)
    rw [← inter_iUnion₂] at h1
    exact (inter_univ {x : M | Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x}) ▸ hcov ▸ h1
  intro e he
  -- a fixed identification of `E` with the Euclidean space
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let D : e.source → ℝ := fun x => ((T : E →L[ℝ] _) ∘L
    ((he.mfderivEquiv x.2 : TangentSpace I (x : M) →L[ℝ] E) ∘L ((L.iso x).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I (x : M)))).det
  have hD : Measurable D := ((ContinuousLinearMap.continuous_det.comp
    (continuous_const.clm_comp continuous_id)).measurable).comp (L.measurable_inChart e he)
  let o₁ : Orientation ℝ E (Fin (finrank ℝ E)) := Orientation.map _ T.toLinearEquiv.symm o₀
  have key : ∀ x : e.source, Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x ↔
      (0 < D x ↔ Orientation.map _ (he.mfderivEquiv x.2).toLinearEquiv (o x) = o₁) := by
    intro x
    let A : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
      ((L.iso x).toLinearEquiv.trans (he.mfderivEquiv x.2).toLinearEquiv).trans T.toLinearEquiv
    have h1 : Orientation.map _ A o₀ = o₀ ↔ 0 < D x :=
      o₀.map_eq_iff_det_pos A (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    have h2 : Orientation.map _ A o₀ = Orientation.map _ T.toLinearEquiv (Orientation.map _
        (he.mfderivEquiv x.2).toLinearEquiv (Orientation.map _ (L.iso x).toLinearEquiv o₀)) := by
      rw [Orientation.map_trans, Orientation.map_trans]
    rw [← h1, h2]
    have h3 : ∀ b : Orientation ℝ E (Fin (finrank ℝ E)), b = o₁ ↔
        Orientation.map _ T.toLinearEquiv b = o₀ := fun b =>
      (Equiv.eq_symm_apply (Orientation.map (Fin (finrank ℝ E)) T.toLinearEquiv))
    rw [h3, ← (Orientation.map _ (he.mfderivEquiv x.2).toLinearEquiv).injective.eq_iff,
      ← (Orientation.map _ T.toLinearEquiv).injective.eq_iff]
    have hne := Module.Ray.ne_neg_self o₀
    have hcard : Nat.card (Fin (finrank ℝ E)) =
        finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) := by simp
    rcases Orientation.eq_or_eq_neg (Orientation.map _ T.toLinearEquiv (Orientation.map _
      (he.mfderivEquiv x.2).toLinearEquiv (Orientation.map _ (L.iso x).toLinearEquiv o₀))) o₀ hcard
      with h4 | h4 <;>
    rcases Orientation.eq_or_eq_neg (Orientation.map _ T.toLinearEquiv (Orientation.map _
      (he.mfderivEquiv x.2).toLinearEquiv (o x))) o₀ hcard with h5 | h5 <;>
    simp [h4, h5, hne, hne.symm]
  have h1 := ho.isOpen_setOf e he o₁
  have h2 : MeasurableSet {x : e.source | 0 < D x ↔
      (x : M) ∈ {x | x ∈ univ ∧ ∃ hx : x ∈ e.source,
        Orientation.map _ (he.mfderivEquiv hx).toLinearEquiv (o x) = o₁}} :=
    (measurableSet_lt measurable_const hD).iff
      (h1.measurableSet.preimage (measurable_subtypeVal (p := (· ∈ e.source))))
  convert MeasurableSet.subtype_image e.open_source.measurableSet h2 using 1
  ext x
  constructor
  · rintro ⟨h3, hx⟩
    exact ⟨⟨x, hx⟩, ((key ⟨x, hx⟩).1 h3).trans
      ⟨fun h => ⟨mem_univ _, hx, h⟩, fun h => h.2.2⟩, rfl⟩
  · rintro ⟨⟨x, hx⟩, h3, rfl⟩
    exact ⟨(key ⟨x, hx⟩).2 (h3.trans ⟨fun h => h.2.2, fun h => ⟨mem_univ _, hx, h⟩⟩), hx⟩

/-- **Oriented frames.** On an oriented manifold of positive dimension there is a measurable
orthonormal frame which carries a given orientation of the Euclidean space to the orientation of the
manifold, at every point. -/
theorem IsOrientationOn.exists_measurableFrame [BorelSpace M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [SecondCountableTopology M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (ho : IsOrientationOn I o univ) (hd : 0 < finrank ℝ E)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E))) :
    ∃ L : MeasurableFrame I M, ∀ x, Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_det_neg (EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (by rwa [finrank_euclideanSpace_fin])
  have hR' : Orientation.map (Fin (finrank ℝ E)) R.toLinearEquiv o₀ = -o₀ :=
    (o₀.map_eq_neg_iff_det_neg R.toLinearEquiv (by simp)).2 (by rw [hR]; norm_num)
  obtain ⟨S, hS, hmem⟩ : ∃ S : Set M, MeasurableSet S ∧ ∀ x, x ∈ S ↔
      Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x :=
    ⟨_, L.measurableSet_orientation_eq ho o₀, fun _ => Iff.rfl⟩
  have : DecidablePred (· ∈ S) := Classical.decPred _
  refine ⟨⟨fun x => if x ∈ S then L.iso x else R.trans (L.iso x), fun e he => ?_⟩, fun x => ?_⟩
  · have h1 := L.measurable_inChart e he
    have h2 : Measurable fun x : e.source =>
        ((he.mfderivEquiv x.2 : TangentSpace I (x : M) →L[ℝ] E) ∘L
          ((L.iso x).toContinuousLinearEquiv :
            EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I (x : M))) ∘L
              (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] _) :=
      ((continuous_id.clm_comp continuous_const).measurable).comp h1
    have h3 := @Measurable.ite _ _ _ _ _ _ (fun x : e.source => (x : M) ∈ S) (fun x => this x)
      (hS.preimage (measurable_subtypeVal (p := (· ∈ e.source)))) h1 h2
    convert h3 using 2 with x
    split_ifs with h <;> rfl
  · by_cases h : x ∈ S
    · simp only [ite_eq_left h]
      exact (hmem x).1 h
    · simp only [ite_eq_right h]
      refine (Orientation.map_trans R.toLinearEquiv (L.iso x).toLinearEquiv o₀).trans ?_
      rw [hR', Orientation.map_neg, ((o x).eq_or_eq_neg (Orientation.map _
        (L.iso x).toLinearEquiv o₀) (Nat.card_fin _)).resolve_left fun h1 => h ((hmem x).2 h1.symm)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

/-- **The star operator in an oriented frame** is the star operator of the Euclidean space, at every
point. -/
theorem MeasurableFrame.inFrame_formStar (L : MeasurableFrame I M)
    {o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) (Fin (finrank ℝ E))} {x : M}
    (hL : Orientation.map _ (L.iso x).toLinearEquiv o₀ = o x) (h : l + k = finrank ℝ E)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    L.inFrame (formStar o h ω) x = hodgeStar o₀ h (L.inFrame ω x) := by
  have h1 := hodgeStar_map (V := EuclideanSpace ℝ (Fin (finrank ℝ E))) o₀ (L.iso x) h (ω x)
  rw [hL] at h1
  exact h1.symm

open MetricExamples in
/-- The unit sphere has a measurable orthonormal frame which is oriented at every point. -/
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {n : ℕ} [Fact (finrank ℝ V = n + 1)] (hn : 0 < n)
    (o : Orientation ℝ V (Fin (n + 1)))
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    ∃ L : MeasurableFrame (𝓡 n) (Metric.sphere (0 : V) 1),
      ∀ x, Orientation.map _ (L.iso x).toLinearEquiv o₀ = (sphereOrientation o).toFun x :=
  (sphereOrientation o).isOrientationOn.exists_measurableFrame (by simpa using hn) o₀
