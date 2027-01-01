/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Mathlib.GroupTheory.CosetCover
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Volumes in a quotient `V / G` by a finite group of linear isometries

`G` is a finite group of linear isometries of a Euclidean space `V` of dimension `n`. The distance
of the orbits of `v` and `w` is `orbitDist G v w = min_g |v - g w|`. A map `f` from a ball of `V`
that is nearly an isometry for this distance has an image with nearly the volume `ω r^n / |G|`.

## Main statements

* `euclideanHausdorffMeasure_le_of_locally_antilipschitz`: an injective map which locally does not
  decrease distances does not decrease the volume.
* `exists_forall_map_ne`: a finite group of linear isometries has a point that is fixed by no
  element `≠ 1`.
* `chamber G u`: the points `v` with `⟪g v, u⟫ < ⟪v, u⟫` for all `g ≠ 1`, an open fundamental
  domain; `card_mul_volume_chamber_inter`: it has the share `1 / |G|` of every invariant set.
* `card_mul_vol_image_closedBall_le`, `le_card_mul_vol_image_closedBall`: the two bounds for the
  volume of the image of a ball.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### Maps that do not decrease distances locally -/

/-- An injective map which locally does not decrease distances, up to a factor `K`, does not
decrease the volume, up to the factor `K ^ d`. -/
theorem MeasurableEmbedding.euclideanHausdorffMeasure_univ_le {X Y : Type*} [EMetricSpace X]
    [EMetricSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] {f : X → Y} (hf : MeasurableEmbedding f) {K : ℝ≥0}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, edist a b ≤ K * edist (f a) (f b)) (d : ℕ) :
    μHE[d] (univ : Set X) ≤ (K : ℝ≥0∞) ^ d * μHE[d] (range f) := by
  have h1 : (μHE[d] : Measure X) ≤ (K : ℝ≥0∞) ^ d • (μHE[d] : Measure Y).comap f := by
    refine Measure.le_of_forall_exists_nhds fun x => ?_
    obtain ⟨U, hU, hK⟩ := h x
    refine ⟨U, hU, fun A hA _ => ?_⟩
    rw [smul_apply, hf.comap_apply, smul_eq_mul]
    rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · simp
    have : Nonempty X := ⟨x₀⟩
    have h2 : LipschitzOnWith K (Function.invFun f) (f '' A) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [Function.leftInverse_invFun hf.injective, Function.leftInverse_invFun hf.injective]
      exact hK a (hA ha) b (hA hb)
    have h3 := h2.euclideanHausdorffMeasure_image_le d
    rwa [← image_comp, Function.invFun_comp hf.injective, image_id] at h3
  calc μHE[d] (univ : Set X) ≤ ((K : ℝ≥0∞) ^ d • (μHE[d] : Measure Y).comap f) univ := h1 univ
    _ = _ := by rw [smul_apply, hf.comap_apply, smul_eq_mul, image_univ]

/-- The same for a map on an open subset of a complete separable space. -/
theorem euclideanHausdorffMeasure_le_of_locally_antilipschitz {X Y : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {O : Set X} (hO : IsOpen O)
    (hf : ContinuousOn f O) (hinj : InjOn f O) {K : ℝ≥0}
    (h : ∀ x ∈ O, ∃ U ∈ 𝓝 x, ∀ a ∈ U ∩ O, ∀ b ∈ U ∩ O, edist a b ≤ K * edist (f a) (f b)) (d : ℕ) :
    μHE[d] O ≤ (K : ℝ≥0∞) ^ d * μHE[d] (f '' O) := by
  have h1 := hf.measurableEmbedding hO.measurableSet hinj
  have h2 := h1.euclideanHausdorffMeasure_univ_le (K := K) (fun x => ?_) d
  · rw [range_domRestrict] at h2
    refine le_trans ?_ h2
    have h3 := (LipschitzWith.subtypeVal O).lipschitzOnWith (s := univ)
      |>.euclideanHausdorffMeasure_image_le d
    simpa using h3
  · obtain ⟨U, hU, hK⟩ := h x x.2
    exact ⟨Subtype.val ⁻¹' U, continuous_subtypeVal.continuousAt hU,
      fun a ha b hb => hK a ⟨ha, a.2⟩ b ⟨hb, b.2⟩⟩

/-! ### The distance of orbits -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The distance of the orbits of `v` and `w` in `V / G`. -/
def orbitDist (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V) : ℝ := ⨅ g : G, dist v (g.1 w)

section orbitDist

variable {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {v w : V}

theorem bddBelow_range_dist (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V) :
    BddBelow (range fun g : G => dist v (g.1 w)) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩

theorem orbitDist_nonneg (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V) : 0 ≤ orbitDist G v w :=
  Real.iInf_nonneg fun _ => dist_nonneg

theorem orbitDist_le_dist (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V) : orbitDist G v w ≤ dist v w :=
  ciInf_le (bddBelow_range_dist G v w) 1

theorem orbitDist_map_self {g : V ≃ₗᵢ[ℝ] V} (hg : g ∈ G) (v : V) : orbitDist G (g v) v = 0 :=
  le_antisymm ((ciInf_le (bddBelow_range_dist G _ _) ⟨g, hg⟩).trans_eq (dist_self _))
    (orbitDist_nonneg G _ _)

@[simp]
theorem orbitDist_zero_right (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v : V) : orbitDist G v 0 = ‖v‖ := by
  simp [orbitDist]

/-- The orbits have distance `0` only if they are equal. -/
theorem exists_eq_of_orbitDist_eq_zero [Finite G] (h : orbitDist G v w = 0) :
    ∃ g ∈ G, v = g w := by
  obtain ⟨g, hg⟩ := exists_eq_ciInf_of_finite (f := fun g : G => dist v (g.1 w))
  exact ⟨g, g.2, dist_eq_zero.1 (hg.trans h)⟩

end orbitDist

/-! ### A fundamental domain -/

section chamber

/-- A finite group of linear isometries has a point which is fixed by no element `≠ 1`. -/
theorem exists_forall_map_ne (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] :
    ∃ u : V, ∀ g ∈ G, g ≠ 1 → g u ≠ u := by
  classical
  have := Fintype.ofFinite G
  let p : G → Submodule ℝ V := fun g => LinearMap.ker (g.1.toLinearMap - LinearMap.id)
  have hp : ∀ g v, v ∈ p g ↔ g.1 v = v := fun g v => by simp [p, sub_eq_zero]
  let s : Finset (Submodule ℝ V) := (Finset.univ.filter fun g : G => g ≠ 1).image p
  have hs : ⊤ ∉ s := by
    intro h
    obtain ⟨g, hg, h1⟩ := Finset.mem_image.1 h
    refine (Finset.mem_filter.1 hg).2 (Subtype.ext (LinearIsometryEquiv.ext fun v => ?_))
    exact (hp g v).1 (h1 ▸ Submodule.mem_top)
  obtain ⟨u, hu⟩ := (ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hs)
  refine ⟨u, fun g hg hg1 h => hu (mem_iUnion₂.2 ⟨p ⟨g, hg⟩, Finset.mem_image.2
    ⟨⟨g, hg⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h2 => hg1 (congrArg Subtype.val h2)⟩,
      rfl⟩, (hp ⟨g, hg⟩ u).2 h⟩)⟩

variable (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (u : V)

/-- The points `v` that are nearer to `u` than the other points `g v` of the orbit. -/
def chamber : Set V := {v | ∀ g ∈ G, g ≠ 1 → inner ℝ (g v) u < inner ℝ v u}

variable {G u}

theorem isOpen_chamber [Finite G] : IsOpen (chamber G u) := by
  have h1 : chamber G u = ⋂ g : G, {v | g ≠ 1 → inner ℝ (g.1 v) u < inner ℝ v u} := by
    ext v
    rw [mem_iInter]
    exact ⟨fun h g hg => h g.1 g.2 fun h2 => hg (Subtype.ext h2),
      fun h g hg hg1 => h ⟨g, hg⟩ fun h2 => hg1 (congrArg Subtype.val h2)⟩
  rw [h1]
  refine isOpen_iInter_of_finite fun g => ?_
  by_cases hg : g = 1
  · simp [hg]
  · simp only [ne_eq, hg, not_false_eq_true, true_imp_iff]
    exact isOpen_lt (by fun_prop) (by fun_prop)

private theorem inv_apply_self (g : V ≃ₗᵢ[ℝ] V) (v : V) : g⁻¹ (g v) = v := g.symm_apply_apply v

private theorem apply_inv_self (g : V ≃ₗᵢ[ℝ] V) (v : V) : g (g⁻¹ v) = v := g.apply_symm_apply v

/-- Two points of the chamber in one orbit are equal. -/
theorem eq_one_of_mem_chamber {v : V} {g : V ≃ₗᵢ[ℝ] V} (hg : g ∈ G) (hv : v ∈ chamber G u)
    (hgv : g v ∈ chamber G u) : g = 1 := by
  by_contra h
  have h1 := hv g hg h
  have h2 := hgv g⁻¹ (G.inv_mem hg) (inv_ne_one.2 h)
  rw [inv_apply_self] at h2
  exact lt_asymm h1 h2

theorem map_ne_of_mem_chamber {v : V} {g : V ≃ₗᵢ[ℝ] V} (hg : g ∈ G) (hg1 : g ≠ 1)
    (hv : v ∈ chamber G u) : g v ≠ v := fun h => hg1 (eq_one_of_mem_chamber hg hv (by rwa [h]))

/-- Near a point of the chamber the distance of the orbits is the distance in `V`. -/
theorem exists_nhds_orbitDist_eq [Finite G] {v : V} (hv : v ∈ chamber G u) :
    ∃ U ∈ 𝓝 v, ∀ a ∈ U, ∀ b ∈ U, orbitDist G a b = dist a b := by
  have h1 : ∀ᶠ p : V × V in 𝓝 (v, v), ∀ g : G, g ≠ 1 → dist p.1 p.2 < dist p.1 (g.1 p.2) := by
    refine eventually_all.2 fun g => ?_
    by_cases hg : g = 1
    · simp [hg]
    have h2 : dist v v < dist v (g.1 v) := by
      rw [dist_self]
      exact dist_pos.2 (map_ne_of_mem_chamber g.2 (fun h => hg (Subtype.ext h)) hv).symm
    have h3 : ContinuousAt (fun p : V × V => dist p.1 p.2) (v, v) := by fun_prop
    have h4 : ContinuousAt (fun p : V × V => dist p.1 (g.1 p.2)) (v, v) := by fun_prop
    filter_upwards [h3.eventually_lt h4 h2] with p hp _ using hp
  rw [nhds_prod_eq] at h1
  obtain ⟨U, hU, h2⟩ := (eventually_prod_self_iff
    (r := fun a b => ∀ g : G, g ≠ 1 → dist a b < dist a (g.1 b))).1 h1
  refine ⟨U, hU, fun a ha b hb => le_antisymm (orbitDist_le_dist G a b) (le_ciInf fun g => ?_)⟩
  by_cases hg : g = 1
  · simp [hg]
  · exact (h2 a ha b hb g hg).le

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Almost every orbit meets the chamber. -/
theorem ae_exists_map_mem_chamber [Finite G] (hu : ∀ g ∈ G, g ≠ 1 → g u ≠ u) :
    ∀ᵐ v : V, ∃ g ∈ G, g v ∈ chamber G u := by
  have h1 : ∀ᵐ v : V, ∀ g : G, g ≠ 1 → ∀ h : G, inner ℝ (g.1 (h.1 v)) u ≠ inner ℝ (h.1 v) u := by
    refine ae_all_iff.2 fun g => ?_
    by_cases hg : g = 1
    · simp [hg]
    simp only [ne_eq, hg, not_false_eq_true, true_imp_iff]
    refine ae_all_iff.2 fun h => ?_
    -- a hyperplane
    let L : V →ₗ[ℝ] ℝ :=
      (innerSL ℝ u).toLinearMap ∘ₗ (g.1.toLinearMap - LinearMap.id) ∘ₗ h.1.toLinearMap
    have hL : ∀ v, L v = inner ℝ (g.1 (h.1 v)) u - inner ℝ (h.1 v) u := fun v => by
      simp only [L, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right]
      rw [real_inner_comm u, real_inner_comm u]
      rfl
    have hker : LinearMap.ker L ≠ ⊤ := by
      intro h2
      refine hu g.1⁻¹ (G.inv_mem g.2) (inv_ne_one.2 fun h3 => hg (Subtype.ext h3)) ?_
      refine ext_inner_left ℝ fun w => ?_
      have h3 : L (h.1.symm w) = 0 := by
        rw [← LinearMap.mem_ker, h2]
        exact Submodule.mem_top
      rw [hL, LinearIsometryEquiv.apply_symm_apply, sub_eq_zero] at h3
      rw [← h3, ← g.1.inner_map_map w (g.1⁻¹ u), apply_inv_self]
    have h2 := Measure.addHaar_submodule volume (LinearMap.ker L) hker
    refine measure_mono_null (fun v hv => ?_) h2
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hv
    rw [SetLike.mem_coe, LinearMap.mem_ker, hL, hv, sub_self]
  filter_upwards [h1] with v hv
  obtain ⟨h, hh⟩ := exists_eq_ciSup_of_finite (f := fun h : G => inner ℝ (h.1 v) u)
  refine ⟨h, h.2, fun g hg hg1 => lt_of_le_of_ne ?_
    (hv ⟨g, hg⟩ (fun h2 => hg1 (congrArg Subtype.val h2)) h)⟩
  have h2 := le_ciSup (f := fun h : G => inner ℝ (h.1 v) u) (finite_range _).bddAbove (⟨g, hg⟩ * h)
  exact h2.trans_eq hh.symm

/-- The chamber has the share `1 / |G|` of every invariant set. -/
theorem card_mul_volume_chamber_inter [Finite G] (hu : ∀ g ∈ G, g ≠ 1 → g u ≠ u) {B : Set V}
    (hB : MeasurableSet B) (hinv : ∀ g ∈ G, ∀ v, g v ∈ B ↔ v ∈ B) :
    Nat.card G * volume (chamber G u ∩ B) = volume B := by
  have hC : MeasurableSet (chamber G u ∩ B) := isOpen_chamber.measurableSet.inter hB
  have h1 : ∀ g : G, volume (g.1 ⁻¹' (chamber G u ∩ B)) = volume (chamber G u ∩ B) := fun g =>
    g.1.measurePreserving.measure_preimage hC.nullMeasurableSet
  have := Fintype.ofFinite G
  have h2 : volume (⋃ g : G, g.1 ⁻¹' (chamber G u ∩ B)) =
      Nat.card G * volume (chamber G u ∩ B) := by
    rw [measure_iUnion]
    · simp_rw [h1]
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
    · intro g h hgh
      refine disjoint_left.2 fun v hv hv' => hgh ?_
      have h3 : (h.1 * g.1⁻¹) (g.1 v) ∈ chamber G u := by
        change h.1 (g.1⁻¹ (g.1 v)) ∈ _
        rw [inv_apply_self]
        exact hv'.1
      have h4 := eq_one_of_mem_chamber (G.mul_mem h.2 (G.inv_mem g.2)) hv.1 h3
      exact Subtype.ext (mul_inv_eq_one.1 h4).symm
    · exact fun g => g.1.continuous.measurable hC
  rw [← h2]
  refine measure_congr ?_
  filter_upwards [ae_exists_map_mem_chamber hu] with v ⟨g, hg, hv⟩
  have h5 : v ∈ ⋃ g : G, g.1 ⁻¹' (chamber G u ∩ B) ↔ v ∈ B := by
    refine ⟨fun h3 => ?_, fun h3 => mem_iUnion.2 ⟨⟨g, hg⟩, hv, (hinv g hg v).2 h3⟩⟩
    obtain ⟨h, h4⟩ := mem_iUnion.1 h3
    exact (hinv h.1 h.2 v).1 h4.2
  exact h5

end chamber

/-! ### The volume of the image of a ball -/

section image

variable [FiniteDimensional ℝ V] {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {G : Subgroup (V ≃ₗᵢ[ℝ] V)} [Finite G] {f : V → X} {r s : ℝ}

/-- The volume of a ball in a Euclidean space of dimension `n`. -/
theorem volume_closedBall_eq_omega [MeasurableSpace V] [BorelSpace V] (x : V) {r : ℝ}
    (hr : 0 ≤ r) :
    volume (closedBall x r) =
      ENNReal.ofReal (MetricMeasure.omega (finrank ℝ V) * r ^ finrank ℝ V) := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have h1 : closedBall x r = e ⁻¹' closedBall (e x) r := by
    rw [e.preimage_closedBall, e.symm_apply_apply]
  rw [h1, e.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, MetricMeasure.omega,
    measureReal_def, mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

private theorem card_mul_vol_chamber [MeasurableSpace V] [BorelSpace V] {u : V}
    (hu : ∀ g ∈ G, g ≠ 1 → g u ≠ u) (hs : 0 ≤ s) :
    Nat.card G * μHE[finrank ℝ V] (chamber G u ∩ closedBall 0 s) =
      ENNReal.ofReal (MetricMeasure.omega (finrank ℝ V) * s ^ finrank ℝ V) := by
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    card_mul_volume_chamber_inter hu measurableSet_closedBall fun g _ v => by simp,
    volume_closedBall_eq_omega 0 hs]

/-- **The upper bound**: if `f` increases the distances of `V / G` in a ball by the factor `K` at
most, the image of a ball has at most the volume `K^n ω s^n / |G|`. -/
theorem card_mul_vol_image_closedBall_le {K : ℝ≥0}
    (h : ∀ v ∈ ball (0 : V) r, ∀ w ∈ ball (0 : V) r, dist (f v) (f w) ≤ K * orbitDist G v w)
    (hs : 0 ≤ s) (hsr : s < r) :
    Nat.card G * μHE[finrank ℝ V] (f '' closedBall 0 s) ≤ (K : ℝ≥0∞) ^ finrank ℝ V *
      ENNReal.ofReal (MetricMeasure.omega (finrank ℝ V) * s ^ finrank ℝ V) := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  obtain ⟨u, hu⟩ := exists_forall_map_ne G
  have hsub : closedBall (0 : V) s ⊆ ball 0 r := closedBall_subset_ball hsr
  have hL : LipschitzOnWith K f (closedBall 0 s) :=
    LipschitzOnWith.of_dist_le_mul fun v hv w hw =>
      (h v (hsub hv) w (hsub hw)).trans
        (mul_le_mul_of_nonneg_left (orbitDist_le_dist G v w) K.coe_nonneg)
  -- the points whose orbit does not meet the chamber
  let Z : Set V := {v | ¬ ∃ g ∈ G, g v ∈ chamber G u}
  have hZ : μHE[finrank ℝ V] (f '' (closedBall 0 s ∩ Z)) = 0 := by
    refine le_antisymm (((hL.mono inter_subset_left).euclideanHausdorffMeasure_image_le _).trans ?_)
      zero_le
    have h1 : volume Z = 0 := ae_iff.1 (ae_exists_map_mem_chamber hu)
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      measure_mono_null inter_subset_right h1, mul_zero]
  have hcov : f '' closedBall 0 s ⊆
      f '' (chamber G u ∩ closedBall 0 s) ∪ f '' (closedBall 0 s ∩ Z) := by
    rintro _ ⟨v, hv, rfl⟩
    by_cases hvZ : v ∈ Z
    · exact Or.inr ⟨v, ⟨hv, hvZ⟩, rfl⟩
    obtain ⟨g, hg, hgv⟩ := not_not.1 hvZ
    have hgv' : g v ∈ closedBall (0 : V) s := by simpa using hv
    refine Or.inl ⟨g v, ⟨hgv, hgv'⟩, dist_le_zero.1 ?_⟩
    simpa [orbitDist_map_self hg v] using h (g v) (hsub hgv') v (hsub hv)
  calc Nat.card G * μHE[finrank ℝ V] (f '' closedBall 0 s)
      ≤ Nat.card G * ((K : ℝ≥0∞) ^ finrank ℝ V *
        μHE[finrank ℝ V] (chamber G u ∩ closedBall 0 s)) := by
        gcongr
        refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
        rw [hZ, add_zero]
        exact (hL.mono inter_subset_right).euclideanHausdorffMeasure_image_le _
    _ = _ := by
        rw [← card_mul_vol_chamber hu hs]
        ring

/-- **The lower bound**: if `f` decreases the distances of `V / G` in a ball by the factor `1 / K`
at most, the image of a ball has at least the volume `K⁻ⁿ ω s^n / |G|`. -/
theorem le_card_mul_vol_image_closedBall {K : ℝ≥0}
    (hc : ContinuousOn f (ball 0 r))
    (h : ∀ v ∈ ball (0 : V) r, ∀ w ∈ ball (0 : V) r, orbitDist G v w ≤ K * dist (f v) (f w))
    (hs : 0 < s) (hsr : s < r) :
    ENNReal.ofReal (MetricMeasure.omega (finrank ℝ V) * s ^ finrank ℝ V) ≤
      Nat.card G * ((K : ℝ≥0∞) ^ finrank ℝ V * μHE[finrank ℝ V] (f '' closedBall 0 s)) := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  obtain ⟨u, hu⟩ := exists_forall_map_ne G
  let O : Set V := chamber G u ∩ ball 0 s
  have hO : IsOpen O := isOpen_chamber.inter isOpen_ball
  have hOs : O ⊆ closedBall 0 s := inter_subset_right.trans ball_subset_closedBall
  have hOr : O ⊆ ball 0 r := hOs.trans (closedBall_subset_ball hsr)
  have hinj : InjOn f O := by
    intro v hv w hw hvw
    have h1 := h v (hOr hv) w (hOr hw)
    rw [hvw, dist_self, mul_zero] at h1
    obtain ⟨g, hg, rfl⟩ := exists_eq_of_orbitDist_eq_zero
      (le_antisymm h1 (orbitDist_nonneg G v w))
    rw [eq_one_of_mem_chamber hg hw.1 hv.1]
    rfl
  have h1 := euclideanHausdorffMeasure_le_of_locally_antilipschitz hO (hc.mono hOr) hinj
    (K := K) (fun v hv => ?_) (finrank ℝ V)
  · -- the sphere has volume `0`
    have h2 : μHE[finrank ℝ V] (chamber G u ∩ closedBall 0 s) = μHE[finrank ℝ V] O := by
      rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      refine measure_congr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (Measure.addHaar_sphere_of_ne_zero volume (0 : V) hs.ne')] with v hv
      have h3 : v ∈ closedBall (0 : V) s ↔ v ∈ ball (0 : V) s :=
        ⟨fun h3 => lt_of_le_of_ne h3 hv, fun h3 => ball_subset_closedBall h3⟩
      exact and_congr_right fun _ => h3
    rw [← card_mul_vol_chamber hu hs.le, h2]
    gcongr
    exact h1.trans (by gcongr)
  · obtain ⟨U, hU, hU'⟩ := exists_nhds_orbitDist_eq hv.1
    refine ⟨U, hU, fun a ha b hb => ?_⟩
    have h3 := h a (hOr ha.2) b (hOr hb.2)
    rw [hU' a ha.1 b hb.1] at h3
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h3

end image
