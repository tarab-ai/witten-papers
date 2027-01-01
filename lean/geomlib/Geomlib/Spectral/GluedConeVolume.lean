/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Metric.GluedCone
import Geomlib.Spectral.MetricQuotient
import Geomlib.Spectral.RadialProfile
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The volume of the glued cone

## Main statements

* `GluedCone.map_mk`: the image of the volume of the disc is `m` times the volume of the glued cone.
* `GluedCone.vol_real_univ`: the volume is `π R² / m`.
* `GluedCone.hasDensityAt_vertex`: the density of the vertex is `1 / m`.
* `GluedCone.isBishopGromovAt_vertex`: the inequality of Bishop and Gromov holds at the vertex.
* `GluedCone.lipAt_comp_mk_le`: the slope of a function at a point that is not the vertex and not on
  the edge.
-/

open MeasureTheory Set Metric Filter MetricMeasure
open scoped Topology ENNReal NNReal

noncomputable section

namespace GluedCone

variable {m : ℕ} {R : ℝ} [NeZero m]

/-- Lebesgue measure of the plane as a Hausdorff measure. -/
theorem vol_complex : vol 2 ℂ = volume := by
  have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ)
  rwa [Complex.finrank_real_complex] at h

/-- The group of the rotations of order `m` has `m` elements. -/
theorem card_nthRoots : (Polynomial.nthRootsFinset m (1 : ℂ)).card = m :=
  (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).card_nthRootsFinset

/-- The rotations of order `m` as a finite set. -/
theorem mem_nthRoots {g : ℂ} : g ∈ Polynomial.nthRootsFinset m (1 : ℂ) ↔ g ∈ rotations m :=
  Polynomial.mem_nthRootsFinset (Nat.pos_of_neZero m) _

/-- A rotation preserves the area. -/
theorem volume_rotate {g : ℂ} (hg : g ∈ rotations m) {A : Set ℂ} (hA : MeasurableSet A) :
    MeasurableSet ((fun z => g * z) '' A) ∧ volume ((fun z => g * z) '' A) = volume A := by
  let c : Circle := ⟨g, mem_sphere_zero_iff_norm.2 (norm_eq_one hg)⟩
  have h1 : (fun z => g * z) '' A = (rotation c).symm ⁻¹' A := by
    rw [← (rotation c).image_eq_preimage_symm]
    rfl
  rw [h1]
  exact ⟨(rotation c).symm.continuous.measurable hA,
    (rotation c).symm.measurePreserving.measure_preimage hA.nullMeasurableSet⟩

variable [Fact (0 < R)]

variable (m R) in
/-- The projection is measurable on the disc. -/
theorem aemeasurable_mk : AEMeasurable (mk m R) (volume.restrict (closedBall 0 R)) :=
  lipschitzOnWith_mk.continuousOn.aemeasurable measurableSet_closedBall

/-- The disc without the centre and the edge. -/
def regular (R : ℝ) : Set ℂ := ball 0 R \ {0}

/-- The disc without the centre and the edge is open. -/
theorem isOpen_regular (R : ℝ) : IsOpen (regular R) := isOpen_ball.sdiff isClosed_singleton

/-- The disc without the centre and the edge is a part of the disc. -/
theorem regular_subset (R : ℝ) : regular R ⊆ closedBall 0 R :=
  sdiff_subset.trans ball_subset_closedBall

/-- The centre and the edge are a null set. -/
theorem volume_closedBall_diff_regular (R : ℝ) : volume (closedBall (0 : ℂ) R \ regular R) = 0 := by
  refine measure_mono_null (t := sphere 0 R ∪ {0}) (fun z hz => ?_) (measure_union_null
    (Measure.addHaar_sphere _ _ _) (measure_singleton _))
  by_cases h : z = 0
  · exact .inr h
  · refine .inl (le_antisymm (mem_closedBall.1 hz.1) (not_lt.1 fun h1 => hz.2 ⟨h1, h⟩))

/-- The points of the disc over the image of a small set. -/
theorem volume_preimage_image {z : ℂ} {r : ℝ} (hr : ball z r ⊆ ball 0 R)
    (h : ∀ x ∈ ball z r, ∀ y ∈ ball z r, ∀ g ∈ rotations m, g ≠ 1 → x ≠ g * y) {A : Set ℂ}
    (hA : MeasurableSet A) (hAr : A ⊆ ball z r) :
    volume (closedBall 0 R ∩ mk m R ⁻¹' (mk m R '' A)) = m * volume A := by
  have hnz : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have h1 : closedBall 0 R ∩ mk m R ⁻¹' (mk m R '' A) =
      ⋃ g ∈ Polynomial.nthRootsFinset m (1 : ℂ), (fun z => g * z) '' A := by
    ext x
    simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_preimage, mem_image, mem_iUnion,
      mem_nthRoots, exists_prop]
    constructor
    · rintro ⟨hx, a, ha, hax⟩
      have ha1 := mem_ball_zero_iff.1 (hr (hAr ha))
      rcases (mk_eq_mk_iff hx ha1.le).1 hax.symm with ⟨g, hg, hxg⟩ | ⟨hxR, g, hg, hxg⟩
      · exact ⟨g, hg, a, ha, hxg.symm⟩
      · rw [hxg, norm_mul, norm_eq_one hg, one_mul] at hxR
        exact absurd hxR ha1.ne
    · rintro ⟨g, hg, a, ha, rfl⟩
      have ha1 := mem_ball_zero_iff.1 (hr (hAr ha))
      exact ⟨by rw [norm_mul, norm_eq_one hg, one_mul]; exact ha1.le, a, ha, (mk_mul hg a).symm⟩
  have hd : (↑(Polynomial.nthRootsFinset m (1 : ℂ)) : Set ℂ).PairwiseDisjoint
      fun g => (fun z => g * z) '' A := by
    intro g hg g' hg' hgg'
    rw [Finset.mem_coe, mem_nthRoots] at hg hg'
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', h2⟩
    have h0 : g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_eq_one hg]; exact one_ne_zero)
    refine h a (hAr ha) a' (hAr ha') (g⁻¹ * g') (mul_mem (inv_mem hg) hg')
      (fun h3 => hgg' ((inv_mul_eq_one₀ h0).1 h3)) ?_
    simp only at h2
    rw [mul_assoc, h2, inv_mul_cancel_left₀ h0]
  rw [h1, measure_biUnion_finset hd fun g hg => (volume_rotate (mem_nthRoots.1 hg) hA).1,
    Finset.sum_congr rfl fun g hg => (volume_rotate (mem_nthRoots.1 hg) hA).2, Finset.sum_const,
    card_nthRoots, nsmul_eq_mul]

/-- The image of a small ball is open. -/
theorem isOpen_image_ball {z : ℂ} {r : ℝ} (hr : ball z r ⊆ ball 0 R) :
    IsOpen (mk m R '' ball z r) := by
  have hnz : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
  have hxR := mem_ball_zero_iff.1 (hr hx)
  refine ⟨min ε (R - ‖x‖), lt_min hε (by linarith), fun p hp => ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_mk_eq p
  rw [mem_ball, dist_comm, dist_mk_mk hxR.le hy, lt_min_iff] at hp
  rcases min_choice (direct m x y) (cross m R x y) with e | e
  · obtain ⟨g, hg, h2⟩ := exists_direct (m := m) x y
    rw [pseudoDist, e, h2] at hp
    refine ⟨g * y, h1 ?_, mk_mul hg y⟩
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact hp.1
  · obtain ⟨b, h, hb, hh, h2⟩ := exists_cross (m := m) (Fact.out : 0 < R).le x y
    rw [pseudoDist, e, h2] at hp
    have h3 := norm_sub_norm_le b x
    rw [hb, norm_sub_rev] at h3
    linarith [norm_nonneg (b - h * y), hp.2]

/-- **The volume of the glued cone**: the image of the volume of the disc is `m` times the
volume. -/
theorem map_mk : (volume.restrict (closedBall (0 : ℂ) R)).map (mk m R) =
    (m : ℝ≥0∞) • vol 2 (GluedCone m R) := by
  have hm := aemeasurable_mk m R
  have hnull := volume_closedBall_diff_regular R
  have h1 : ∀ x : ℂ, ∃ r > 0, x ∈ regular R → ball x r ⊆ ball 0 R ∧ ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      dist (mk m R y) (mk m R z) = ‖y - z‖ ∧ ∀ g ∈ rotations m, g ≠ 1 → y ≠ g * z := by
    intro x
    by_cases hx : x ∈ regular R
    · obtain ⟨r, hr, h⟩ := exists_isometry_ball (m := m) hx.2 (mem_ball_zero_iff.1 hx.1)
      exact ⟨r, hr, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose r hr h1 using h1
  obtain ⟨T, hTF, hT, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => ball x (r x)) (s := regular R)
    fun x _ => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x))
  set W : Set (GluedCone m R) := ⋃ x ∈ T, mk m R '' ball x (r x)
  have hV (x : ℂ) (hx : x ∈ T) : MeasurableSet (mk m R '' ball x (r x)) :=
    (isOpen_image_ball (h1 x (hTF hx)).1).measurableSet
  have hW : MeasurableSet W := MeasurableSet.biUnion hT hV
  have hWc : closedBall 0 R ∩ mk m R ⁻¹' Wᶜ ⊆ closedBall 0 R \ regular R := by
    rintro x ⟨hx, hxW⟩
    refine ⟨hx, fun hxF => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hxF)
    exact hxW (mem_iUnion₂.2 ⟨y, hy, x, hxy, rfl⟩)
  -- both measures vanish outside of `W`
  have h2 : ((m : ℝ≥0∞) • vol 2 (GluedCone m R)).restrict W =
      (m : ℝ≥0∞) • vol 2 (GluedCone m R) := by
    refine Measure.restrict_eq_self_of_ae_mem (measure_mono_null
      (t := mk m R '' (closedBall 0 R \ regular R)) (fun p hp => ?_) ?_)
    · obtain ⟨x, hx, rfl⟩ := exists_mk_eq p
      exact ⟨x, hWc ⟨mem_closedBall_zero_iff.2 hx, hp⟩, rfl⟩
    · have h3 := (lipschitzOnWith_mk (m := m) (R := R)).mono (sdiff_subset (t := regular R))
        |>.euclideanHausdorffMeasure_image_le 2
      have h4 : (μHE[2] : Measure ℂ) (closedBall 0 R \ regular R) = 0 := by
        rw [show (μHE[2] : Measure ℂ) = volume from vol_complex]
        exact hnull
      rw [h4, mul_zero, nonpos_iff_eq_zero] at h3
      rw [smul_apply, h3, smul_zero]
  have h3 : ((volume.restrict (closedBall (0 : ℂ) R)).map (mk m R)).restrict W =
      (volume.restrict (closedBall (0 : ℂ) R)).map (mk m R) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    change (volume.restrict (closedBall (0 : ℂ) R)).map (mk m R) Wᶜ = 0
    rw [Measure.map_apply_of_aemeasurable hm hW.compl, Measure.restrict_apply'
      measurableSet_closedBall, inter_comm]
    exact measure_mono_null hWc hnull
  rw [← h2, ← h3, Measure.restrict_biUnion_congr hT]
  intro x hx
  obtain ⟨h4, h5⟩ := h1 x (hTF hx)
  ext s hs
  have hcont : ContinuousOn (mk m R) (ball x (r x)) :=
    lipschitzOnWith_mk.continuousOn.mono (h4.trans ball_subset_closedBall)
  have hA : MeasurableSet (ball x (r x) ∩ mk m R ⁻¹' s) :=
    hcont.measurableSet_inter_preimage measurableSet_ball hs
  have h6 : s ∩ mk m R '' ball x (r x) = mk m R '' (ball x (r x) ∩ mk m R ⁻¹' s) := by
    rw [inter_comm (ball x (r x)), image_preimage_inter]
  have h7 : vol 2 (GluedCone m R) (mk m R '' (ball x (r x) ∩ mk m R ⁻¹' s)) =
      volume (ball x (r x) ∩ mk m R ⁻¹' s) := by
    rw [← vol_complex]
    refine IsMetricQuotient.vol_image_of_isometry fun y hy z hz => ?_
    rw [(h5 y hy.1 z hz.1).1, dist_eq_norm]
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.map_apply_of_aemeasurable hm (hs.inter (hV x hx)), Measure.restrict_apply'
      measurableSet_closedBall, inter_comm, h6, smul_apply, smul_eq_mul, h7]
  exact volume_preimage_image h4 (fun y hy z hz => (h5 y hy z hz).2) hA inter_subset_left

/-- The volume of a measurable set, computed in the disc. -/
theorem mul_vol {S : Set (GluedCone m R)} (hS : MeasurableSet S) :
    m * vol 2 (GluedCone m R) S = volume (closedBall 0 R ∩ mk m R ⁻¹' S) := by
  rw [← smul_eq_mul, ← smul_apply, ← map_mk, Measure.map_apply_of_aemeasurable
    (aemeasurable_mk m R) hS, Measure.restrict_apply' measurableSet_closedBall, inter_comm]

instance : IsFiniteMeasure (vol 2 (GluedCone m R)) := by
  refine ⟨?_⟩
  have h1 := mul_vol (m := m) (R := R) MeasurableSet.univ
  have h2 : volume (closedBall (0 : ℂ) R ∩ mk m R ⁻¹' univ) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top
  rw [← h1] at h2
  exact ENNReal.lt_top_of_mul_ne_top_right h2.ne (Nat.cast_ne_zero.2 (NeZero.ne m))

/-- **The volume of an annulus round the vertex.** -/
theorem vol_annulus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : vol 2 (GluedCone m R)
    {x | a < dist x (vertex m R) ∧ dist x (vertex m R) ≤ b} =
      ENNReal.ofReal (Real.pi / m * (min b R ^ 2 - a ^ 2)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have hS : MeasurableSet {x : GluedCone m R | a < dist x (vertex m R) ∧
      dist x (vertex m R) ≤ b} := by measurability
  have h1 : closedBall 0 R ∩ mk m R ⁻¹' {x | a < dist x (vertex m R) ∧
      dist x (vertex m R) ≤ b} = closedBall 0 (min b R) \ closedBall 0 a := by
    ext z
    simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_preimage, mem_ofPred_eq, Set.mem_sdiff,
      le_min_iff, not_le]
    refine ⟨fun ⟨h, h2⟩ => ?_, fun ⟨⟨h, h2⟩, h3⟩ => ⟨h2, ?_⟩⟩
    · rw [dist_vertex h] at h2
      exact ⟨⟨h2.2, h⟩, h2.1⟩
    · rw [dist_vertex h2]
      exact ⟨h3, h⟩
  have h2 := mul_vol (m := m) (R := R) hS
  have hball (r : ℝ) (hr : 0 ≤ r) :
      volume (closedBall (0 : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [Complex.volume_closedBall, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hr, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have h3 : volume (closedBall (0 : ℂ) (min b R) \ closedBall 0 a) =
      ENNReal.ofReal (Real.pi * (min b R ^ 2 - a ^ 2)) := by
    rcases le_or_gt a (min b R) with h | h
    · rw [measure_sdiff (closedBall_subset_closedBall h)
        measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
        hball _ (ha.trans h), hball _ ha, ← ENNReal.ofReal_sub _ (by positivity), mul_sub]
    · rw [sdiff_eq_bot_iff.2 (closedBall_subset_closedBall h.le), bot_eq_empty, measure_empty,
        eq_comm, ENNReal.ofReal_eq_zero]
      refine mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ?_
      have h4 : 0 ≤ min b R := le_min hb (Fact.out : 0 < R).le
      nlinarith
  rw [h1, h3] at h2
  have h4 : (m : ℝ≥0∞) * ENNReal.ofReal (Real.pi / m * (min b R ^ 2 - a ^ 2)) =
      ENNReal.ofReal (Real.pi * (min b R ^ 2 - a ^ 2)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hm.le]
    congr 1
    field_simp
  rw [← h4] at h2
  exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 (NeZero.ne m)) (ENNReal.natCast_ne_top _)).1 h2

/-- The volume is `π R² / m`. -/
theorem vol_real_univ : (vol 2 (GluedCone m R)).real univ = Real.pi * R ^ 2 / m := by
  have hR : 0 < R := Fact.out
  have h1 : volume (closedBall (0 : ℂ) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [Complex.volume_closedBall, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hR.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have h2 := congrArg ENNReal.toReal (mul_vol (m := m) (R := R) MeasurableSet.univ)
  rw [preimage_univ, inter_univ, h1, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at h2
  rw [eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne m)), mul_comm]
  exact h2

/-- The area of the unit disc. -/
theorem omega_two : omega 2 = Real.pi := by
  rw [omega_eq]
  norm_num

/-- **The density of the vertex** is `1 / m`. -/
theorem hasDensityAt_vertex : HasDensityAt 2 (vol 2 (GluedCone m R)) (vertex m R) (1 / m) := by
  have hR : 0 < R := Fact.out
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  have h1 := vol_annulus (m := m) (R := R) (a := 0) (b := r) le_rfl hr.1.le
  have h2 : closedBall (vertex m R) r = {x | 0 < dist x (vertex m R) ∧
      dist x (vertex m R) ≤ r} ∪ {vertex m R} := by
    ext x
    rcases eq_or_ne x (vertex m R) with rfl | hx
    · simp [hr.1.le]
    · simp [hx, dist_pos]
  have h3 : vol 2 (GluedCone m R) {vertex m R} = 0 := by
    have h4 := mul_vol (m := m) (R := R) (measurableSet_singleton (vertex m R))
    have h5 : closedBall 0 R ∩ mk m R ⁻¹' {vertex m R} ⊆ {0} := fun z hz => by
      have h6 := dist_vertex (m := m) (mem_closedBall_zero_iff.1 hz.1)
      rw [mem_singleton_iff.1 hz.2, dist_self, eq_comm, norm_eq_zero] at h6
      exact h6
    rw [measure_mono_null h5 (measure_singleton _)] at h4
    exact (mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne m))
  have h4 : vol 2 (GluedCone m R) (closedBall (vertex m R) r) =
      ENNReal.ofReal (Real.pi / m * r ^ 2) := by
    refine le_antisymm ?_ ?_
    · rw [h2]
      refine (measure_union_le _ _).trans_eq ?_
      rw [h3, add_zero, h1, min_eq_left hr.2]
      ring_nf
    · refine le_of_eq_of_le ?_ (measure_mono (h2 ▸ subset_union_left))
      rw [h1, min_eq_left hr.2]
      ring_nf
  rw [measureReal_def, h4, ENNReal.toReal_ofReal (by positivity), omega_two]
  have := hr.1.ne'
  have := Real.pi_pos.ne'
  field_simp

/-- **The inequality of Bishop and Gromov** at the vertex. -/
theorem isBishopGromovAt_vertex : IsBishopGromovAt 2 (vol 2 (GluedCone m R)) (vertex m R) := by
  intro r A s S hr hrA hsS hrs hAS
  have hR : 0 < R := Fact.out
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have hs := hr.trans hrs
  have hA := hr.trans hrA.le
  have hS := hs.trans hsS.le
  have hπ : 0 ≤ Real.pi / m := by positivity
  rw [vol_annulus hs hS, vol_annulus hr hA, ENNReal.ofReal_mul hπ, ENNReal.ofReal_mul hπ, mul_assoc,
    mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rcases le_total R s with h1 | h1
  · rw [min_eq_right (h1.trans hsS.le), ENNReal.ofReal_of_nonpos (by nlinarith), zero_mul]
    exact zero_le
  · rw [← ENNReal.ofReal_mul' (by nlinarith), ← ENNReal.ofReal_mul' (by nlinarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total S R with h2 | h2
    · rw [min_eq_left h2, min_eq_left (hAS.trans h2), mul_comm]
    · rw [min_eq_right h2]
      have hsq : r ^ 2 ≤ s ^ 2 := by gcongr
      have hsq1 : A ^ 2 ≤ S ^ 2 := by gcongr
      have hsq2 : R ^ 2 ≤ S ^ 2 := by gcongr
      have hsq3 : s ^ 2 ≤ R ^ 2 := by gcongr
      have hsq4 : r ^ 2 ≤ A ^ 2 := by gcongr
      rcases le_total A R with h3 | h3
      · rw [min_eq_left h3]
        nlinarith [mul_nonneg (sub_nonneg.2 hsq2) (sub_nonneg.2 hsq4)]
      · rw [min_eq_right h3]
        have hsq5 : R ^ 2 ≤ A ^ 2 := by gcongr
        nlinarith [mul_nonneg (sub_nonneg.2 hsq) (sub_nonneg.2 hsq5),
          mul_nonneg (sub_nonneg.2 (hsq.trans hsq3)) (sub_nonneg.2 hsq1)]

/-- **The slope** of a function on the glued cone is at least the slope of its lift to the disc, at
a point that is not the centre and not on the edge. (They are equal.) -/
theorem lipAt_comp_mk_le (u : GluedCone m R → ℝ) {z : ℂ} (hz : z ∈ regular R) :
    lipAt (fun w => u (mk m R w)) z ≤ lipAt u (mk m R z) := by
  obtain ⟨r, hr, -, h⟩ := exists_isometry_ball (m := m) hz.2 (mem_ball_zero_iff.1 hz.1)
  have hz1 := mem_ball_self (x := z) hr
  have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ ball z r :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)
  have ht : Tendsto (mk m R) (𝓝[≠] z) (𝓝[≠] (mk m R z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((lipschitzOnWith_mk.continuousOn.continuousAt
        (closedBall_mem_nhds_of_mem hz.1)).tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [hev, self_mem_nhdsWithin] with w hw hwz h1
      have h2 := (h w hw z hz1).1
      rw [mem_singleton_iff.1 h1, dist_self, eq_comm, norm_eq_zero, sub_eq_zero] at h2
      exact hwz h2
  rw [lipAt, lipAt]
  calc limsup (fun w => ‖u (mk m R w) - u (mk m R z)‖ₑ / edist w z) (𝓝[≠] z)
      = limsup ((fun y => ‖u y - u (mk m R z)‖ₑ / edist y (mk m R z)) ∘ mk m R) (𝓝[≠] z) := by
        refine limsup_congr ?_
        filter_upwards [hev] with w hw
        rw [Function.comp_apply, edist_dist, edist_dist, (h w hw z hz1).1, dist_eq_norm]
    _ ≤ _ := by
        rw [limsup_comp]
        exact limsup_le_limsup_of_le ht

end GluedCone

end
