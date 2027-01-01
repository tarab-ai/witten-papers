/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Quotients of metric spaces by finite groups of isometries

The quotient of a metric space `X` by a finite group `G` of isometries has the distance
`d(q x, q y) = min_g d(x, g y)`. The elements of `G` may have fixed points.

## Main definitions

* `IsMetricQuotient G q`: the map `q : X → P` is the projection to the quotient `X / G`.

## Main statements

* `IsMetricQuotient.eq_iff`: the fibres of `q` are the orbits.
* `IsMetricQuotient.exists_isometry_ball`: `q` is an isometry near points without isotropy.
* `IsMetricQuotient.map_vol`: if the points with isotropy are a null set, the volume of `X` is
  mapped to `|G|` times the volume of `P`.
* `exists_isMetricQuotient`: the quotient by a finite group exists.
* `IsMetricQuotient.firstEigenvalue_vol`, `IsMetricQuotient.energy_map`,
  `IsMetricQuotient.variance_map`: the lowest eigenvalue of `P` in terms of the functions
  `u ∘ q` on `X`.
-/

open MeasureTheory Set Filter Metric MetricMeasure
open scoped ENNReal NNReal Topology Pointwise

noncomputable section

/-- `P` with the map `q` is the metric quotient `X / G` for a group `G` of isometries. -/
def IsMetricQuotient {X P : Type*} [MetricSpace X] [MetricSpace P] (G : Subgroup (X ≃ᵢ X))
    (q : X → P) : Prop :=
  Function.Surjective q ∧ ∀ x y, dist (q x) (q y) = ⨅ g : G, dist x (g.1 y)

namespace IsMetricQuotient

variable {X P : Type*} [MetricSpace X] [MetricSpace P] {G : Subgroup (X ≃ᵢ X)} {q : X → P}

/-- The points of `X` that are fixed by an element `≠ 1` of `G`. -/
def fixedPoints (G : Subgroup (X ≃ᵢ X)) : Set X := {x | ∃ g ∈ G, g ≠ 1 ∧ g x = x}

/-! ### The projection -/

theorem dist_le (hq : IsMetricQuotient G q) (x y : X) (g : G) : dist (q x) (q y) ≤ dist x (g.1 y) :=
  (hq.2 x y).trans_le (ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩ g)

theorem lipschitzWith (hq : IsMetricQuotient G q) : LipschitzWith 1 q :=
  LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using hq.dist_le x y 1

theorem continuous (hq : IsMetricQuotient G q) : Continuous q := hq.lipschitzWith.continuous

theorem apply_eq (hq : IsMetricQuotient G q) {g : X ≃ᵢ X} (hg : g ∈ G) (x : X) : q (g x) = q x :=
  dist_le_zero.1 ((hq.dist_le (g x) x ⟨g, hg⟩).trans_eq (dist_self _))

/-- Example: the quotient by the trivial group is the space itself. -/
theorem of_isometryEquiv (e : X ≃ᵢ P) : IsMetricQuotient (⊥ : Subgroup (X ≃ᵢ X)) e := by
  refine ⟨e.surjective, fun x y => ?_⟩
  rw [e.dist_eq, ciInf_unique]
  exact congrArg (fun g : X ≃ᵢ X => dist x (g y))
    (Subgroup.mem_bot.1 (default : (⊥ : Subgroup (X ≃ᵢ X))).2).symm

variable [Finite G]

theorem exists_dist_eq (hq : IsMetricQuotient G q) (x y : X) :
    ∃ g : G, dist (q x) (q y) = dist x (g.1 y) := by
  obtain ⟨g, hg⟩ := exists_eq_ciInf_of_finite (f := fun g : G => dist x (g.1 y))
  exact ⟨g, (hq.2 x y).trans hg.symm⟩

/-- The fibres of `q` are the orbits. -/
theorem eq_iff (hq : IsMetricQuotient G q) {x y : X} : q x = q y ↔ ∃ g ∈ G, g y = x := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := hq.exists_dist_eq x y
    rw [h, dist_self] at hg
    exact ⟨g, g.2, (dist_eq_zero.1 hg.symm).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact hq.apply_eq hg y

theorem image_ball (hq : IsMetricQuotient G q) (x : X) (r : ℝ) : q '' ball x r = ball (q x) r := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hq.lipschitzWith.dist_le_mul y x).trans_lt (by simpa using hy)
  · intro hp
    obtain ⟨y, rfl⟩ := hq.1 p
    obtain ⟨g, hg⟩ := hq.exists_dist_eq x y
    refine ⟨g.1 y, ?_, hq.apply_eq g.2 y⟩
    rw [mem_ball, dist_comm, ← hg, dist_comm]
    exact hp

/-- Near a point without isotropy the projection is an isometry, and different points are not
equivalent. -/
theorem exists_isometry_ball (hq : IsMetricQuotient G q) {x : X} (hx : x ∉ fixedPoints G) :
    ∃ r > 0, ∀ y ∈ ball x r, ∀ z ∈ ball x r, dist (q y) (q z) = dist y z ∧
      ∀ g ∈ G, g ≠ 1 → dist y z < dist y (g z) := by
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ g ∈ G, g ≠ 1 → δ ≤ dist x (g x) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ g : G, g.1 ≠ 1 → δ ≤ dist x (g.1 x) := by
      refine eventually_all.2 fun g => ?_
      by_cases hg : g.1 = 1
      · exact .of_forall fun _ h => absurd hg h
      · have h2 : 0 < dist x (g.1 x) := dist_pos.2 fun h => hx ⟨g, g.2, hg, h.symm⟩
        filter_upwards [Ioo_mem_nhdsGT h2] with δ hδ _ using hδ.2.le
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, fun g hg => h2 ⟨g, hg⟩⟩
  refine ⟨δ / 4, by positivity, fun y hy z hz => ?_⟩
  have h2 : ∀ g ∈ G, g ≠ 1 → dist y z < dist y (g z) := by
    intro g hg hg1
    have h3 := dist_triangle4 x y (g z) (g x)
    have h4 := dist_triangle_right y z x
    rw [g.dist_eq, dist_comm x y] at h3
    rw [mem_ball] at hy hz
    linarith [h1 g hg hg1]
  refine ⟨le_antisymm (by simpa using hq.dist_le y z 1) ?_, h2⟩
  obtain ⟨g, hg⟩ := hq.exists_dist_eq y z
  rw [hg]
  by_cases hg1 : g.1 = 1
  · rw [hg1]
    rfl
  · exact (h2 g g.2 hg1).le

/-- Punctured neighbourhoods, at a point without isotropy. -/
theorem map_nhdsNE (hq : IsMetricQuotient G q) {x : X} (hx : x ∉ fixedPoints G) :
    map q (𝓝[≠] x) = 𝓝[≠] (q x) := by
  obtain ⟨r, hr, h⟩ := hq.exists_isometry_ball hx
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) fun s hs => ?_
  · exact hq.continuous.continuousAt.mono_left nhdsWithin_le_nhds
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), self_mem_nhdsWithin]
      with y hy hyx h1
    have h2 := (h y hy x (mem_ball_self hr)).1
    rw [h1, dist_self] at h2
    exact hyx (dist_eq_zero.1 h2.symm)
  · obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (mem_map.1 hs)
    refine Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, ?_⟩
    rintro p ⟨hp, hpx⟩
    rw [← hq.image_ball] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    exact h1 ⟨hy, fun h2 => hpx (congrArg q h2)⟩

/-- The local Lipschitz constant of a function on the quotient, at a point without isotropy. -/
theorem lipAt_comp (hq : IsMetricQuotient G q) (u : P → ℝ) {x : X} (hx : x ∉ fixedPoints G) :
    lipAt (fun y => u (q y)) x = lipAt u (q x) := by
  obtain ⟨r, hr, h⟩ := hq.exists_isometry_ball hx
  rw [eq_comm, lipAt, ← hq.map_nhdsNE hx, lipAt]
  refine (limsup_comp _ _ _).symm.trans (limsup_congr ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
  rw [Function.comp_apply, edist_dist, edist_dist, (h y hy x (mem_ball_self hr)).1]

/-- A Lipschitz function on `X` that is invariant under `G` comes from a Lipschitz function on the
quotient. -/
theorem exists_lipschitzWith_comp_eq (hq : IsMetricQuotient G q) {K : ℝ≥0} {v : X → ℝ}
    (hv : LipschitzWith K v) (h : ∀ g ∈ G, ∀ x, v (g x) = v x) :
    ∃ u : P → ℝ, LipschitzWith K u ∧ ∀ x, u (q x) = v x := by
  have h1 : ∀ x, v (Function.surjInv hq.1 (q x)) = v x := fun x => by
    obtain ⟨g, hg, h2⟩ := hq.eq_iff.1 (Function.surjInv_eq hq.1 (q x))
    rw [← h2, h g hg]
  refine ⟨fun p => v (Function.surjInv hq.1 p), LipschitzWith.of_dist_le_mul fun p p' => ?_, h1⟩
  obtain ⟨x, rfl⟩ := hq.1 p
  obtain ⟨y, rfl⟩ := hq.1 p'
  obtain ⟨g, hg⟩ := hq.exists_dist_eq x y
  rw [h1, h1, hg, ← h g.1 g.2 y]
  exact hv.dist_le_mul _ _

/-! ### The volume -/

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace P] [BorelSpace P]
  [SecondCountableTopology X] {n : ℕ}

omit [Finite G] [SecondCountableTopology X] in
/-- On a set on which the projection is an isometry it preserves the volume. -/
theorem vol_image_of_isometry {s : Set X} (hs : ∀ x ∈ s, ∀ y ∈ s, dist (q x) (q y) = dist x y) :
    vol n P (q '' s) = vol n X s := by
  have h1 : Isometry fun x : s => q x := Isometry.of_dist_eq fun x y => hs x x.2 y y.2
  have h2 : Isometry fun x : s => (x : X) := isometry_subtypeVal
  have h3 := h1.euclideanHausdorffMeasure_image (d := n) univ
  have h4 := h2.euclideanHausdorffMeasure_image (d := n) univ
  rw [image_univ, Subtype.range_coe] at h4
  rw [vol, vol, h4, ← h3, image_univ]
  congr 1
  ext p
  simp

omit [SecondCountableTopology X] [MeasurableSpace P] [BorelSpace P] in
/-- The volume of the orbit of a set without equivalent points. -/
theorem vol_preimage_image (hq : IsMetricQuotient G q) {A : Set X} (hA : MeasurableSet A)
    (h : ∀ y ∈ A, ∀ z ∈ A, ∀ g ∈ G, g ≠ 1 → y ≠ g z) :
    vol n X (q ⁻¹' (q '' A)) = Nat.card G * vol n X A := by
  have := Fintype.ofFinite G
  have h1 : q ⁻¹' (q '' A) = ⋃ g : G, g.1 '' A := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨g, hg, rfl⟩ := hq.eq_iff.1 hxy.symm
      exact ⟨⟨g, hg⟩, y, hy, rfl⟩
    · rintro ⟨g, y, hy, rfl⟩
      exact ⟨y, hy, (hq.apply_eq g.2 y).symm⟩
  have hd : Pairwise (Function.onFun Disjoint fun g : G => g.1 '' A) := by
    intro g g' hgg'
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h2⟩
    refine h y hy z hz (g.1⁻¹ * g'.1) (G.mul_mem (G.inv_mem g.2) g'.2)
      (fun h3 => hgg' (Subtype.ext (inv_mul_eq_one.1 h3))) ?_
    rw [IsometryEquiv.mul_apply, h2, IsometryEquiv.inv_apply_self]
  rw [h1, measure_iUnion hd fun g =>
    g.1.toHomeomorph.measurableEmbedding.measurableSet_image' hA, tsum_fintype]
  have h2 : ∀ g : G, vol n X (g.1 '' A) = vol n X A := fun g =>
    g.1.isometry.euclideanHausdorffMeasure_image A
  simp only [h2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- **The volume of the quotient**: the volume of `X` is mapped to `|G|` times the volume of
`P`. -/
theorem map_vol (hq : IsMetricQuotient G q) (h0 : vol n X (fixedPoints G) = 0) :
    (vol n X).map q = (Nat.card G : ℝ≥0∞) • vol n P := by
  have hm := hq.continuous.measurable
  have h1 : ∀ x : X, ∃ r > 0, x ∈ (fixedPoints G)ᶜ → ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      dist (q y) (q z) = dist y z ∧ ∀ g ∈ G, g ≠ 1 → dist y z < dist y (g z) := by
    intro x
    by_cases hx : x ∈ fixedPoints G
    · exact ⟨1, one_pos, fun h => absurd hx h⟩
    · obtain ⟨r, hr, h⟩ := hq.exists_isometry_ball hx
      exact ⟨r, hr, fun _ => h⟩
  choose r hr h1 using h1
  obtain ⟨T, hTF, hT, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => ball x (r x)) (s := (fixedPoints G)ᶜ)
    fun x _ => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x))
  set W : Set P := ⋃ x ∈ T, q '' ball x (r x)
  have hW : MeasurableSet W := MeasurableSet.biUnion hT fun x _ => by
    rw [hq.image_ball]
    exact measurableSet_ball
  have hWc : q ⁻¹' Wᶜ ⊆ fixedPoints G := by
    intro x hx
    by_contra hxF
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hxF)
    exact hx (mem_iUnion₂.2 ⟨y, hy, x, hxy, rfl⟩)
  -- both measures vanish outside of `W`
  have h2 : ((Nat.card G : ℝ≥0∞) • vol n P).restrict W = (Nat.card G : ℝ≥0∞) • vol n P := by
    refine Measure.restrict_eq_self_of_ae_mem (measure_mono_null (t := q '' fixedPoints G)
      (fun p hp => ?_) ?_)
    · obtain ⟨x, rfl⟩ := hq.1 p
      exact ⟨x, hWc hp, rfl⟩
    · have h3 := hq.lipschitzWith.lipschitzOnWith.euclideanHausdorffMeasure_image_le
        (s := fixedPoints G) n
      rw [show μHE[n] (fixedPoints G) = 0 from h0, mul_zero, nonpos_iff_eq_zero] at h3
      rw [smul_apply, h3, smul_zero]
  have h3 : ((vol n X).map q).restrict W = (vol n X).map q := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    change (vol n X).map q Wᶜ = 0
    rw [Measure.map_apply hm hW.compl]
    exact measure_mono_null hWc h0
  rw [← h2, ← h3, Measure.restrict_biUnion_congr hT]
  intro x hx
  have h4 := h1 x (hTF hx)
  ext s hs
  have hV : MeasurableSet (q '' ball x (r x)) := by
    rw [hq.image_ball]
    exact measurableSet_ball
  have h5 : s ∩ q '' ball x (r x) = q '' (q ⁻¹' s ∩ ball x (r x)) :=
    (image_preimage_inter _ _ _).symm
  have h6 : vol n P (q '' (q ⁻¹' s ∩ ball x (r x))) = vol n X (q ⁻¹' s ∩ ball x (r x)) :=
    vol_image_of_isometry fun y hy z hz => (h4 y hy.2 z hz.2).1
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.map_apply hm (hs.inter hV),
    h5, smul_apply, smul_eq_mul, h6]
  refine hq.vol_preimage_image ((hm hs).inter measurableSet_ball) fun y hy z hz g hg hg1 h6 => ?_
  have h7 := (h4 y hy.2 z hz.2).2 g hg hg1
  rw [← h6, dist_self] at h7
  exact absurd h7 (not_lt.2 dist_nonneg)

omit [SecondCountableTopology X] in
theorem energy_map (hq : IsMetricQuotient G q) (h0 : vol n X (fixedPoints G) = 0) {u : P → ℝ}
    (hu : Continuous u) :
    energy ((vol n X).map q) u = energy (vol n X) fun x => u (q x) := by
  rw [energy, energy, lintegral_map ((measurable_lipAt hu).pow_const 2) hq.continuous.measurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 h0] with x hx
  rw [hq.lipAt_comp u hx]

omit [Finite G] [SecondCountableTopology X] in
theorem variance_map (hq : IsMetricQuotient G q) {u : P → ℝ} (hu : Continuous u) :
    variance ((vol n X).map q) u = variance (vol n X) fun x => u (q x) := by
  have h1 : ⨍ y, u y ∂(vol n X).map q = ⨍ x, u (q x) ∂vol n X := by
    rw [average_eq, average_eq, integral_map hq.continuous.aemeasurable
      hu.measurable.aestronglyMeasurable, measureReal_def, measureReal_def,
      Measure.map_apply hq.continuous.measurable MeasurableSet.univ, preimage_univ]
  rw [variance, variance, h1, integral_map hq.continuous.aemeasurable]
  exact ((hu.measurable.sub_const _).pow_const 2).aestronglyMeasurable

/-- The lowest eigenvalue of the quotient is that of the image of the volume of `X`. -/
theorem firstEigenvalue_vol (hq : IsMetricQuotient G q) (h0 : vol n X (fixedPoints G) = 0) :
    firstEigenvalue (vol n P) = firstEigenvalue ((vol n X).map q) := by
  rw [hq.map_vol h0, firstEigenvalue_smul_measure (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    (ENNReal.natCast_ne_top _)]

end IsMetricQuotient

/-! ### Existence -/

/-- **The metric quotient by a finite group of isometries exists.** -/
theorem exists_isMetricQuotient.{u} {X : Type u} [MetricSpace X] (G : Subgroup (X ≃ᵢ X))
    [Finite G] : ∃ (P : Type u) (_ : MetricSpace P) (q : X → P), IsMetricQuotient G q := by
  have hb : ∀ x y : X, BddBelow (range fun g : G => dist x (g.1 y)) := fun x y =>
    ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
  have he : ∀ x y : X, ∃ g : G, dist x (g.1 y) = ⨅ g : G, dist x (g.1 y) := fun x y =>
    exists_eq_ciInf_of_finite (f := fun g : G => dist x (g.1 y))
  have hcomm : ∀ x y : X, ⨅ g : G, dist x (g.1 y) ≤ ⨅ g : G, dist y (g.1 x) := by
    intro x y
    obtain ⟨g, hg⟩ := he y x
    rw [← hg]
    refine (ciInf_le (hb x y) g⁻¹).trans_eq ?_
    rw [← g.1.dist_eq, dist_comm]
    exact congrArg (dist · _) (g.1.apply_symm_apply y)
  let D : PseudoMetricSpace X :=
    { dist := fun x y => ⨅ g : G, dist x (g.1 y)
      dist_self := fun x => le_antisymm ((ciInf_le (hb x x) 1).trans_eq (dist_self x))
        (Real.iInf_nonneg fun _ => dist_nonneg)
      dist_comm := fun x y => le_antisymm (hcomm x y) (hcomm y x)
      dist_triangle := fun x y z => by
        obtain ⟨g, hg⟩ := he x y
        obtain ⟨h, hh⟩ := he y z
        refine (ciInf_le (hb x z) (g * h)).trans ?_
        rw [← hg, ← hh, ← g.1.dist_eq y]
        exact dist_triangle _ _ _ }
  exact ⟨@SeparationQuotient X D.toUniformSpace.toTopologicalSpace, inferInstance,
    @SeparationQuotient.mk X D.toUniformSpace.toTopologicalSpace,
    @SeparationQuotient.surjective_mk X D.toUniformSpace.toTopologicalSpace, fun x y => rfl⟩
