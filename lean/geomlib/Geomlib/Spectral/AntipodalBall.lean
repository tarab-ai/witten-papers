/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.ConvexRetraction
import Geomlib.Spectral.RadialBall

/-!
# The flat ball with antipodal points of the boundary identified

`AntipodalBall n` is the closed unit ball of `ℝⁿ`, in which each point `z` of the boundary is
identified with `-z`, with the quotient metric: the distance of the classes of `x` and `y` is the
minimum of `|x - y|` and of the infimum of `|x - z| + |z + y|` over the points `z` of the unit
sphere. Two passages through the boundary are never shorter than none.

## Main statements

* `AntipodalBall.jump`, `AntipodalBall.instMetricSpace`: the metric.
* `AntipodalBall.mk_eq_mk_iff`: the points that are identified.
* `AntipodalBall.le_dist`: it is the largest metric that is at most `|x - y|` and for which
  antipodal points of the boundary have the distance `0`.
* `AntipodalBall.ofPoint`: the map `ℝⁿ → AntipodalBall n`, the class of the nearest point of the
  ball.
* `AntipodalBall.vol_eq`: the volume is the image of the volume of the ball.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The length of the shortest way from `x` to `y` through the boundary: from `x` to a point `z` of
the unit sphere, and from `-z` to `y`. -/
def AntipodalBall.jump (x y : 𝔼 n) : ℝ := ⨅ z : sphere (0 : 𝔼 n) 1, (‖x - z‖ + ‖(z : 𝔼 n) + y‖)

namespace AntipodalBall

/-- A way through the boundary has at least the length `jump x y`. -/
theorem jump_le (x y : 𝔼 n) {z : 𝔼 n} (hz : ‖z‖ = 1) : jump x y ≤ ‖x - z‖ + ‖z + y‖ :=
  ciInf_le (f := fun z : sphere (0 : 𝔼 n) 1 => ‖x - z‖ + ‖(z : 𝔼 n) + y‖)
    ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩ ⟨z, by simpa using hz⟩

/-- The length of a way is not negative. -/
theorem jump_nonneg (x y : 𝔼 n) : 0 ≤ jump x y := Real.iInf_nonneg fun z => by positivity

/-- A shortest way exists. -/
theorem exists_jump_eq [NeZero n] (x y : 𝔼 n) :
    ∃ z : 𝔼 n, ‖z‖ = 1 ∧ jump x y = ‖x - z‖ + ‖z + y‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have : Nonempty (sphere (0 : 𝔼 n) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨z, hz⟩ := (by fun_prop : Continuous fun z : sphere (0 : 𝔼 n) 1 =>
    ‖x - z‖ + ‖(z : 𝔼 n) + y‖).exists_forall_le_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact ⟨z, by simp, le_antisymm (jump_le x y (by simp)) (le_ciInf hz)⟩

/-- The shortest way through the boundary from `y` to `x` is as long as the one from `x` to `y`. -/
theorem jump_comm [NeZero n] (x y : 𝔼 n) : jump x y = jump y x := by
  have h : ∀ x y : 𝔼 n, jump x y ≤ jump y x := fun x y => by
    obtain ⟨z, hz, h⟩ := exists_jump_eq y x
    rw [h]
    refine (jump_le x y (z := -z) (by simpa using hz)).trans_eq ?_
    rw [sub_neg_eq_add, add_comm x z, neg_add_eq_sub, add_comm]
  exact le_antisymm (h x y) (h y x)

/-- The triangle inequality for a way through the boundary and a segment. -/
theorem jump_le_add [NeZero n] (x y w : 𝔼 n) : jump x w ≤ jump x y + ‖y - w‖ := by
  obtain ⟨z, hz, h⟩ := exists_jump_eq x y
  rw [h]
  have h1 : ‖z + w‖ ≤ ‖z + y‖ + ‖y - w‖ := by
    have := norm_sub_le (z + y) (y - w)
    rwa [show z + y - (y - w) = z + w by abel] at this
  linarith [jump_le x w hz]

/-- Two passages through the boundary are not shorter than the segment. -/
theorem norm_sub_le_jump_add_jump [NeZero n] (x y w : 𝔼 n) : ‖x - w‖ ≤ jump x y + jump y w := by
  obtain ⟨z, hz, h⟩ := exists_jump_eq x y
  obtain ⟨z', hz', h'⟩ := exists_jump_eq y w
  rw [h, h']
  have h1 := norm_add_le (x - z + (z + y)) (y - z' - (z' + w))
  have h2 := norm_add_le (x - z) (z + y - (y - z') - (z' + w))
  have h3 := norm_sub_le (z + y - (y - z')) (z' + w)
  have h4 := norm_sub_le (z + y) (y - z')
  rw [show x - z + (z + y - (y - z') - (z' + w)) = x - w by abel] at h2
  linarith

/-- The distance of the classes of two points. -/
def preDist (x y : 𝔼 n) : ℝ := min ‖x - y‖ (jump x y)

/-- The triangle inequality. -/
theorem preDist_triangle [NeZero n] (x y w : 𝔼 n) : preDist x w ≤ preDist x y + preDist y w := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub x y w
  have h2 := jump_le_add x y w
  have h3 := norm_sub_le_jump_add_jump x y w
  have h4 := jump_le_add w y x
  rw [jump_comm w x, jump_comm w y, norm_sub_rev y x] at h4
  simp only [preDist]
  rcases min_choice ‖x - y‖ (jump x y) with h | h <;>
    rcases min_choice ‖y - w‖ (jump y w) with h' | h' <;> rw [h, h']
  · exact (min_le_left _ _).trans h1
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans h2
  · exact (min_le_left _ _).trans h3

/-- The closed unit ball, with the distance `preDist`. -/
def Pre (n : ℕ) : Type := closedBall (0 : 𝔼 n) 1

/-- The point of `ℝⁿ`. -/
def Pre.val (x : Pre n) : 𝔼 n := Subtype.val x

/-- The point of the ball. -/
def Pre.of (x : 𝔼 n) (hx : ‖x‖ ≤ 1) : Pre n := ⟨x, by simpa using hx⟩

/-- The point of `ℝⁿ` of a point of the ball. -/
@[simp] theorem Pre.val_of (x : 𝔼 n) (hx : ‖x‖ ≤ 1) : (Pre.of x hx).val = x := rfl

/-- The points are in the closed unit ball. -/
theorem Pre.norm_val_le (x : Pre n) : ‖x.val‖ ≤ 1 := by simpa [Pre.val] using x.2

/-- The distance `preDist` on the closed unit ball; antipodal points of the boundary have the
distance `0`. -/
instance [NeZero n] : PseudoMetricSpace (Pre n) where
  dist x y := preDist x.val y.val
  dist_self x := by simp [preDist, jump_nonneg]
  dist_comm x y := by rw [preDist, preDist, norm_sub_rev, jump_comm]
  dist_triangle x y w := preDist_triangle _ _ _

end AntipodalBall

/-- **The flat unit ball with antipodal points of the boundary identified.** -/
def AntipodalBall (n : ℕ) [NeZero n] : Type := SeparationQuotient (AntipodalBall.Pre n)

namespace AntipodalBall

variable [NeZero n]

/-- The metric of the space is the quotient metric. -/
instance instMetricSpace : MetricSpace (AntipodalBall n) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (Pre n)))

/-- The Borel sets of the space. -/
instance : MeasurableSpace (AntipodalBall n) := borel _

/-- The measurable sets are the Borel sets. -/
instance : BorelSpace (AntipodalBall n) := ⟨rfl⟩

/-- The class of a point of the ball. -/
def mk (x : 𝔼 n) (hx : ‖x‖ ≤ 1) : AntipodalBall n := SeparationQuotient.mk (Pre.of x hx)

/-- The distance of two classes. -/
theorem dist_mk {x y : 𝔼 n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist (mk x hx) (mk y hy) = min ‖x - y‖ (jump x y) :=
  SeparationQuotient.dist_mk (Pre.of x hx) (Pre.of y hy)

/-- Every point of the space is the class of a point of the ball. -/
theorem exists_mk_eq (p : AntipodalBall n) : ∃ (x : 𝔼 n) (hx : ‖x‖ ≤ 1), mk x hx = p := by
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
  exact ⟨x.val, x.norm_val_le, rfl⟩

/-- **The points that are identified** are the antipodal points of the boundary. -/
theorem mk_eq_mk_iff {x y : 𝔼 n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    mk x hx = mk y hy ↔ x = y ∨ ‖x‖ = 1 ∧ y = -x := by
  rw [← dist_eq_zero, dist_mk]
  constructor
  · intro h
    rcases min_choice ‖x - y‖ (jump x y) with h1 | h1 <;> rw [h1] at h
    · exact .inl (sub_eq_zero.1 (norm_eq_zero.1 h))
    · obtain ⟨z, hz, h2⟩ := exists_jump_eq x y
      rw [h] at h2
      have h3 : ‖x - z‖ = 0 := by linarith [norm_nonneg (x - z), norm_nonneg (z + y)]
      have h4 : ‖z + y‖ = 0 := by linarith [norm_nonneg (x - z), norm_nonneg (z + y)]
      rw [norm_eq_zero, sub_eq_zero] at h3
      rw [norm_eq_zero, ← h3, add_comm, add_eq_zero_iff_eq_neg] at h4
      exact .inr ⟨h3 ▸ hz, h4⟩
  · rintro (rfl | ⟨h, rfl⟩)
    · simp [jump_nonneg]
    · refine le_antisymm ((min_le_right _ _).trans ((jump_le x (-x) h).trans (by simp)))
        (le_min (norm_nonneg _) (jump_nonneg _ _))

/-- **The metric is the quotient metric**: it is the largest one that is at most the Euclidean
distance and in which antipodal points of the boundary have the distance `0`. -/
theorem le_dist {δ : 𝔼 n → 𝔼 n → ℝ} (h1 : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → δ x y ≤ ‖x - y‖)
    (h2 : ∀ z, ‖z‖ = 1 → δ z (-z) ≤ 0) (h3 : ∀ x y w, δ x w ≤ δ x y + δ y w) {x y : 𝔼 n}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : δ x y ≤ dist (mk x hx) (mk y hy) := by
  rw [dist_mk]
  refine le_min (h1 x y hx hy) ?_
  obtain ⟨z, hz, h⟩ := exists_jump_eq x y
  rw [h]
  have h4 := h1 (-z) y (by simp [hz]) hy
  rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm y z] at h4
  linarith [h3 x z y, h3 z (-z) y, h1 x z hx hz.le, h2 z hz]

/-! ### The map from the Euclidean space -/

private theorem exists_retraction (n : ℕ) : ∃ P : 𝔼 n → 𝔼 n, LipschitzWith 1 P ∧
    (∀ x, P x ∈ closedBall (0 : 𝔼 n) 1) ∧ ∀ x ∈ closedBall (0 : 𝔼 n) 1, P x = x := by
  obtain ⟨P, h1, h2, h3, -⟩ := (convex_closedBall (0 : 𝔼 n) 1).exists_lipschitz_retraction
    isClosed_closedBall ⟨0, by simp⟩
  exact ⟨P, h1, h2, h3⟩

/-- The nearest point of the closed unit ball. -/
def retract (n : ℕ) : 𝔼 n → 𝔼 n := (exists_retraction n).choose

omit [NeZero n] in
/-- The nearest point is in the ball. -/
theorem norm_retract_le (x : 𝔼 n) : ‖retract n x‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 ((exists_retraction n).choose_spec.2.1 x)

omit [NeZero n] in
/-- The nearest point of a point of the ball is the point. -/
theorem retract_eq {x : 𝔼 n} (hx : ‖x‖ ≤ 1) : retract n x = x :=
  (exists_retraction n).choose_spec.2.2 x (by simpa using hx)

/-- The class of the nearest point of the ball. -/
def ofPoint (x : 𝔼 n) : AntipodalBall n := mk (retract n x) (norm_retract_le x)

/-- The value of the map at a point of the ball. -/
theorem ofPoint_eq {x : 𝔼 n} (hx : ‖x‖ ≤ 1) : ofPoint x = mk x hx := by
  rw [ofPoint, mk_eq_mk_iff]
  exact .inl (retract_eq hx)

/-- The distance of the classes of two points of the ball. -/
theorem dist_ofPoint {x y : 𝔼 n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist (ofPoint x) (ofPoint y) = min ‖x - y‖ (jump x y) := by
  rw [ofPoint_eq hx, ofPoint_eq hy, dist_mk]

/-- The map does not increase distances. -/
theorem lipschitzWith_ofPoint : LipschitzWith 1 (ofPoint : 𝔼 n → AntipodalBall n) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [ofPoint, ofPoint, dist_mk]
  refine (min_le_left _ _).trans ?_
  rw [← dist_eq_norm]
  exact (exists_retraction n).choose_spec.1.dist_le_mul x y

/-- Antipodal points of the boundary have the same class. -/
theorem ofPoint_neg {x : 𝔼 n} (hx : ‖x‖ = 1) : ofPoint (-x) = ofPoint x := by
  rw [ofPoint_eq hx.le, ofPoint_eq (by simp [hx]), eq_comm, mk_eq_mk_iff]
  exact .inr ⟨hx, rfl⟩

/-- The closed ball is mapped onto the space. -/
theorem surjOn_ofPoint : SurjOn (ofPoint : 𝔼 n → AntipodalBall n) (closedBall 0 1) univ := by
  intro p _
  obtain ⟨x, hx, rfl⟩ := exists_mk_eq p
  exact ⟨x, by simpa using hx, ofPoint_eq hx⟩

/-- The map is injective on the open ball. -/
theorem injOn_ofPoint : InjOn (ofPoint : 𝔼 n → AntipodalBall n) (ball 0 1) := by
  intro x hx y hy h
  rw [mem_ball_zero_iff] at hx hy
  rw [ofPoint_eq hx.le, ofPoint_eq hy.le, mk_eq_mk_iff] at h
  exact h.resolve_right fun h1 => hx.ne h1.1

/-- The space is compact. -/
instance : CompactSpace (AntipodalBall n) := by
  rw [← isCompact_univ_iff, ← surjOn_ofPoint.image_eq_of_mapsTo (mapsTo_univ _ _)]
  exact (isCompact_closedBall _ _).image lipschitzWith_ofPoint.continuous

/-- In the interior the map is locally an isometry: a way through the boundary has at least the
length `2 - |x| - |y|`. -/
theorem dist_ofPoint_eq {x y : 𝔼 n} (h : ‖x - y‖ + ‖x‖ + ‖y‖ ≤ 2) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist (ofPoint x) (ofPoint y) = ‖x - y‖ := by
  rw [dist_ofPoint hx hy]
  refine min_eq_left ?_
  obtain ⟨z, hz, h1⟩ := exists_jump_eq x y
  rw [h1]
  have h2 := norm_sub_norm_le z x
  have h3 := norm_sub_norm_le z (-y)
  rw [norm_neg, sub_neg_eq_add] at h3
  rw [norm_sub_rev] at h2
  linarith

/-- Near a point of the interior the map is an isometry. -/
theorem exists_nhds_dist_ofPoint_eq {x : 𝔼 n} (hx : ‖x‖ < 1) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, dist (ofPoint a) (ofPoint b) = ‖a - b‖ := by
  refine ⟨ball x ((1 - ‖x‖) / 2), ball_mem_nhds x (by linarith), fun a ha b hb => ?_⟩
  rw [mem_ball, dist_eq_norm] at ha hb
  have h1 : ‖a‖ ≤ ‖x‖ + ‖a - x‖ := by simpa using norm_add_le x (a - x)
  have h2 : ‖b‖ ≤ ‖x‖ + ‖b - x‖ := by simpa using norm_add_le x (b - x)
  have h3 : ‖a - b‖ ≤ ‖a - x‖ + ‖b - x‖ := by
    simpa using norm_sub_le (a - x) (b - x)
  exact dist_ofPoint_eq (by linarith) (by linarith) (by linarith)

/-! ### The volume -/

/-- **The volume** of the space is the image of the volume of the ball. -/
theorem vol_eq : vol n (AntipodalBall n) = (volume.restrict (closedBall 0 1)).map ofPoint := by
  have h1 : vol n (AntipodalBall n) ≤ (volume.restrict (closedBall 0 1)).map ofPoint :=
    vol_le_map_of_surjOn lipschitzWith_ofPoint surjOn_ofPoint
  refine le_antisymm h1 ?_
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : 𝔼 n) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have := Measure.isFiniteMeasure_map (volume.restrict (closedBall (0 : 𝔼 n) 1))
    (ofPoint : 𝔼 n → AntipodalBall n)
  have := isFiniteMeasure_of_le _ h1
  refine (map_le_smul_vol (NeZero.pos n) lipschitzWith_ofPoint.continuous injOn_ofPoint
    one_ne_zero fun x hx _ => ?_).trans_eq (by simp)
  obtain ⟨U, hU, h⟩ := exists_nhds_dist_ofPoint_eq (mem_ball_zero_iff.1 hx)
  refine ⟨U, hU, fun a ha b hb => ?_⟩
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, h a ha b hb, dist_eq_norm]

/-- The volume is finite. -/
instance : IsFiniteMeasure (vol n (AntipodalBall n)) := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : 𝔼 n) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  rw [vol_eq]
  exact Measure.isFiniteMeasure_map _ _

/-- The volume is the volume of the unit ball. -/
theorem vol_real_univ : (vol n (AntipodalBall n)).real univ = omega n := by
  rw [vol_eq, measureReal_def, Measure.map_apply lipschitzWith_ofPoint.continuous.measurable
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, omega, measureReal_def,
    Measure.addHaar_closedBall_eq_addHaar_ball]

end AntipodalBall

end MetricMeasure
