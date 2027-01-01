/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.FirstEigenvalue
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# A flat cone whose edge is glued to itself

Let `m ≥ 1` and `R > 0`. The flat cone of angle `2π / m`, cut off at the distance `R` from the
vertex, is the quotient of the disc `B = {z ∈ ℂ : |z| ≤ R}` by the rotations `z ↦ g z`, `gᵐ = 1`.
Its edge is a circle of length `2πR / m`. `GluedCone m R` is this cone with the edge glued to itself
by the half turn: the points `z` and `h z` with `|z| = R` and `h²ᵐ = 1` are identified. It is a
closed surface, a projective plane with a cone point.

The distance is the quotient distance. A shortest path crosses the edge at most once, so
`d(z, w) = min (min_g |z - g w|) (min_{b, h} (|z - b| + |b - h w|))` with `gᵐ = 1`, `|b| = R` and
`h²ᵐ = 1`.

## Main definitions

* `GluedCone.direct`, `GluedCone.cross`: the two terms.
* `GluedCone m R`, `GluedCone.mk`.

## Main statements

* `GluedCone.mk_eq_mk_iff`: the points that are identified.
* `GluedCone.le_pseudoDist`: the distance is the largest one which is at most the distance
  of the plane and is zero for the identified points.
-/

open Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

namespace GluedCone

/-- The rotations of order `n`, as complex numbers. -/
def rotations (n : ℕ) : Set ℂ := {g | g ^ n = 1}

/-- A rotation has absolute value `1`. -/
theorem norm_eq_one {n : ℕ} [NeZero n] {g : ℂ} (hg : g ∈ rotations n) : ‖g‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hg (NeZero.ne n)

/-- The number `1` is a rotation. -/
theorem one_mem (n : ℕ) : (1 : ℂ) ∈ rotations n := one_pow n

/-- The product of two rotations. -/
theorem mul_mem {n : ℕ} {g h : ℂ} (hg : g ∈ rotations n) (hh : h ∈ rotations n) :
    g * h ∈ rotations n := by
  change (g * h) ^ n = 1
  rw [mul_pow, hg, hh, one_mul]

/-- The inverse of a rotation. -/
theorem inv_mem {n : ℕ} {g : ℂ} (hg : g ∈ rotations n) : g⁻¹ ∈ rotations n := by
  change g⁻¹ ^ n = 1
  rw [inv_pow, hg, inv_one]

/-- A rotation of order `m` is a rotation of order `2m`. -/
theorem mem_two_mul {m : ℕ} {g : ℂ} (hg : g ∈ rotations m) : g ∈ rotations (2 * m) := by
  change g ^ (2 * m) = 1
  rw [mul_comm, pow_mul, hg, one_pow]

/-- The set of the rotations of order `n` is compact. -/
theorem isCompact_rotations (n : ℕ) [NeZero n] : IsCompact (rotations n) := by
  refine isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
    (isBounded_closedBall (x := (0 : ℂ)) (r := 1) |>.subset fun g hg => ?_)
  rw [mem_closedBall_zero_iff, norm_eq_one hg]

/-- A rotation preserves the distance. -/
theorem norm_mul_sub_mul {n : ℕ} [NeZero n] {g : ℂ} (hg : g ∈ rotations n) (z w : ℂ) :
    ‖g * z - g * w‖ = ‖z - w‖ := by rw [← mul_sub, norm_mul, norm_eq_one hg, one_mul]

variable (m : ℕ) (R : ℝ)

/-- The distance of `z` and `w` in the cone, without a crossing of the edge. -/
def direct (z w : ℂ) : ℝ := sInf ((fun g => ‖z - g * w‖) '' rotations m)

/-- The length of the shortest path from `z` to `w` which crosses the edge. -/
def cross (z w : ℂ) : ℝ :=
  sInf ((fun p : ℂ × ℂ => ‖z - p.1‖ + ‖p.1 - p.2 * w‖) '' (sphere 0 R ×ˢ rotations (2 * m)))

variable {m R}

/-- Every rotation gives an upper bound for `direct`. -/
theorem direct_le {g : ℂ} (hg : g ∈ rotations m) (z w : ℂ) : direct m z w ≤ ‖z - g * w‖ :=
  csInf_le ⟨0, by rintro _ ⟨g, -, rfl⟩; exact norm_nonneg _⟩ ⟨g, hg, rfl⟩

/-- Every point of the edge and every rotation give an upper bound for `cross`. -/
theorem cross_le {b h : ℂ} (hb : ‖b‖ = R) (hh : h ∈ rotations (2 * m)) (z w : ℂ) :
    cross m R z w ≤ ‖z - b‖ + ‖b - h * w‖ :=
  csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; positivity⟩
    ⟨(b, h), ⟨mem_sphere_zero_iff_norm.2 hb, hh⟩, rfl⟩

variable [NeZero m]

/-- The minimum in the definition of `direct` is attained. -/
theorem exists_direct (z w : ℂ) : ∃ g ∈ rotations m, direct m z w = ‖z - g * w‖ := by
  obtain ⟨g, hg, h⟩ := ((isCompact_rotations m).image_of_continuousOn
    (f := fun g => ‖z - g * w‖) (by fun_prop)).sInf_mem
      ((show (rotations m).Nonempty from ⟨1, one_mem m⟩).image _)
  exact ⟨g, hg, h.symm⟩

/-- The minimum in the definition of `cross` is attained. -/
theorem exists_cross (hR : 0 ≤ R) (z w : ℂ) : ∃ b h, ‖b‖ = R ∧ h ∈ rotations (2 * m) ∧
    cross m R z w = ‖z - b‖ + ‖b - h * w‖ := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have h1 : (sphere (0 : ℂ) R ×ˢ rotations (2 * m)).Nonempty :=
    ((NormedSpace.sphere_nonempty (x := (0 : ℂ))).2 hR).prod ⟨1, one_mem _⟩
  obtain ⟨p, hp, h⟩ := (((isCompact_sphere (0 : ℂ) R).prod
    (isCompact_rotations (2 * m))).image_of_continuousOn
      (f := fun p : ℂ × ℂ => ‖z - p.1‖ + ‖p.1 - p.2 * w‖) (by fun_prop)).sInf_mem (h1.image _)
  exact ⟨p.1, p.2, mem_sphere_zero_iff_norm.1 hp.1, hp.2, h.symm⟩

/-- The two terms are `≥ 0`. -/
theorem direct_nonneg (z w : ℂ) : 0 ≤ direct m z w := by
  obtain ⟨g, -, h⟩ := exists_direct (m := m) z w
  rw [h]
  positivity

/-- The two terms are `≥ 0`. -/
theorem cross_nonneg (hR : 0 ≤ R) (z w : ℂ) : 0 ≤ cross m R z w := by
  obtain ⟨b, h, -, -, h1⟩ := exists_cross (m := m) hR z w
  rw [h1]
  positivity

/-- The first term is symmetric. -/
theorem direct_comm (z w : ℂ) : direct m z w = direct m w z := by
  have key (z w : ℂ) : direct m z w ≤ direct m w z := by
    obtain ⟨g, hg, h⟩ := exists_direct (m := m) w z
    rw [h]
    refine (direct_le (inv_mem hg) z w).trans_eq ?_
    have h0 : g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_eq_one hg]; exact one_ne_zero)
    rw [← norm_mul_sub_mul hg, mul_inv_cancel_left₀ h0, norm_sub_rev]
  exact le_antisymm (key z w) (key w z)

/-- The second term is symmetric. -/
theorem cross_comm (hR : 0 ≤ R) (z w : ℂ) : cross m R z w = cross m R w z := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have key (z w : ℂ) : cross m R z w ≤ cross m R w z := by
    obtain ⟨b, h, hb, hh, h1⟩ := exists_cross (m := m) hR w z
    rw [h1]
    have h0 : h ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_eq_one hh]; exact one_ne_zero)
    refine (cross_le (b := h⁻¹ * b) (by rw [norm_mul, norm_eq_one (inv_mem hh), one_mul, hb])
      (inv_mem hh) z w).trans_eq ?_
    rw [← norm_mul_sub_mul hh z, mul_inv_cancel_left₀ h0, norm_mul_sub_mul (inv_mem hh),
      norm_sub_rev (h * z), norm_sub_rev b w, add_comm]
  exact le_antisymm (key z w) (key w z)

/-- The distance of the images of two points of the disc. -/
def pseudoDist (m : ℕ) (R : ℝ) (z w : ℂ) : ℝ := min (direct m z w) (cross m R z w)

/-- The triangle inequality: a path which crosses the edge twice is not shorter than a path that
crosses it at most once. -/
theorem pseudoDist_triangle (hR : 0 ≤ R) (x y z : ℂ) :
    pseudoDist m R x z ≤ pseudoDist m R x y + pseudoDist m R y z := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  obtain ⟨g, hg, h1⟩ := exists_direct (m := m) x y
  obtain ⟨g', hg', h2⟩ := exists_direct (m := m) y z
  obtain ⟨b, h, hb, hh, h3⟩ := exists_cross (m := m) hR x y
  obtain ⟨b', h', hb', hh', h4⟩ := exists_cross (m := m) hR y z
  have hnb : ‖h * b'‖ = R := by rw [norm_mul, norm_eq_one hh, one_mul, hb']
  rw [pseudoDist, pseudoDist, pseudoDist]
  rcases min_choice (direct m x y) (cross m R x y) with e1 | e1 <;>
    rcases min_choice (direct m y z) (cross m R y z) with e2 | e2 <;> rw [e1, e2]
  · refine (min_le_left _ _).trans ((direct_le (mul_mem hg hg') x z).trans ?_)
    rw [h1, h2, ← norm_mul_sub_mul hg y, mul_assoc]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · refine (min_le_right _ _).trans ((cross_le (b := g * b')
      (by rw [norm_mul, norm_eq_one hg, one_mul, hb']) (mul_mem (mem_two_mul hg) hh') x z).trans ?_)
    rw [h1, h4, ← norm_mul_sub_mul hg y, ← norm_mul_sub_mul hg b', mul_assoc]
    linarith [norm_sub_le_norm_sub_add_norm_sub x (g * y) (g * b')]
  · refine (min_le_right _ _).trans ((cross_le hb (mul_mem hh (mem_two_mul hg')) x z).trans ?_)
    rw [h3, h2, ← norm_mul_sub_mul hh y, mul_assoc]
    linarith [norm_sub_le_norm_sub_add_norm_sub b (h * y) (h * (g' * z))]
  · refine (min_le_right _ _).trans ((cross_le hnb (mul_mem hh hh') x z).trans ?_)
    rw [h3, h4, ← norm_mul_sub_mul hh y, ← norm_mul_sub_mul hh b', mul_assoc]
    linarith [norm_sub_le_norm_sub_add_norm_sub x b (h * b'),
      norm_sub_le_norm_sub_add_norm_sub b (h * y) (h * b')]

/-- The distance is `≥ 0`. -/
theorem pseudoDist_nonneg (hR : 0 ≤ R) (z w : ℂ) : 0 ≤ pseudoDist m R z w :=
  le_min (direct_nonneg z w) (cross_nonneg hR z w)

omit [NeZero m] in
/-- The distance is at most the distance in the plane. -/
theorem pseudoDist_le (z w : ℂ) : pseudoDist m R z w ≤ ‖z - w‖ := by
  have h := (min_le_left (direct m z w) (cross m R z w)).trans (direct_le (one_mem m) z w)
  rwa [one_mul] at h

/-- The distance is symmetric. -/
theorem pseudoDist_comm (hR : 0 ≤ R) (z w : ℂ) : pseudoDist m R z w = pseudoDist m R w z := by
  rw [pseudoDist, pseudoDist, direct_comm, cross_comm hR]

/-- The points with distance `0`. -/
theorem pseudoDist_eq_zero_iff (hR : 0 ≤ R) {z w : ℂ} : pseudoDist m R z w = 0 ↔
    (∃ g ∈ rotations m, z = g * w) ∨ ‖z‖ = R ∧ ∃ h ∈ rotations (2 * m), z = h * w := by
  constructor
  · intro h0
    rcases min_choice (direct m z w) (cross m R z w) with e | e
    · obtain ⟨g, hg, h⟩ := exists_direct (m := m) z w
      rw [pseudoDist, e, h, norm_eq_zero, sub_eq_zero] at h0
      exact .inl ⟨g, hg, h0⟩
    · obtain ⟨b, h, hb, hh, h1⟩ := exists_cross (m := m) hR z w
      rw [pseudoDist, e, h1] at h0
      have h2 := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h0
      rw [norm_eq_zero, sub_eq_zero, norm_eq_zero, sub_eq_zero] at h2
      exact .inr ⟨by rw [h2.1, hb], h, hh, h2.1.trans h2.2⟩
  · refine fun h => le_antisymm ?_ (pseudoDist_nonneg hR z w)
    rcases h with ⟨g, hg, h⟩ | ⟨hz, g, hg, h⟩
    · refine (min_le_left _ _).trans ((direct_le hg z w).trans_eq ?_)
      rw [h, sub_self, norm_zero]
    · refine (min_le_right _ _).trans ((cross_le hz hg z w).trans_eq ?_)
      rw [← h, sub_self, norm_zero, add_zero]

/-- **The distance is the quotient distance**: it is the largest pseudo-distance on the disc that is
at most the distance of the plane and vanishes for the points that are identified. -/
theorem le_pseudoDist (hR : 0 ≤ R) {D : ℂ → ℂ → ℝ} (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hle : ∀ z w, D z w ≤ ‖z - w‖) (h1 : ∀ g ∈ rotations m, ∀ w, D (g * w) w = 0)
    (h2 : ∀ h ∈ rotations (2 * m), ∀ w, ‖w‖ = R → D (h * w) w = 0) (z w : ℂ) :
    D z w ≤ pseudoDist m R z w := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  refine le_min ?_ ?_
  · obtain ⟨g, hg, h⟩ := exists_direct (m := m) z w
    rw [h]
    have := htri z (g * w) w
    rw [h1 g hg] at this
    linarith [hle z (g * w)]
  · obtain ⟨b, h, hb, hh, e⟩ := exists_cross (m := m) hR z w
    rw [e]
    have h0 : h ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_eq_one hh]; exact one_ne_zero)
    have h3 := htri z b w
    have h4 := htri b (h⁻¹ * b) w
    have h5 := h2 h hh (h⁻¹ * b) (by rw [norm_mul, norm_eq_one (inv_mem hh), one_mul, hb])
    rw [mul_inv_cancel_left₀ h0] at h5
    have h6 : ‖h⁻¹ * b - w‖ = ‖b - h * w‖ := by
      rw [← norm_mul_sub_mul hh, mul_inv_cancel_left₀ h0]
    linarith [hle z b, hle (h⁻¹ * b) w]

/-! ### The space -/

/-- The disc of radius `R` with the pseudo-distance of the glued cone. -/
def Disc (_ : ℕ) (R : ℝ) : Type := closedBall (0 : ℂ) R

omit [NeZero m] in
/-- A point of the disc. -/
def Disc.of (z : ℂ) (h : ‖z‖ ≤ R) : Disc m R := ⟨z, mem_closedBall_zero_iff.2 h⟩

instance : PseudoMetricSpace (Disc m R) where
  dist z w := pseudoDist m R z.1 w.1
  dist_self z := (pseudoDist_eq_zero_iff (nonneg_of_mem_closedBall z.2)).2
    (.inl ⟨1, one_mem m, (one_mul _).symm⟩)
  dist_comm z w := pseudoDist_comm (nonneg_of_mem_closedBall z.2) z.1 w.1
  dist_triangle x y z := pseudoDist_triangle (nonneg_of_mem_closedBall x.2) x.1 y.1 z.1

end GluedCone

/-- **The flat cone of angle `2π / m`, cut off at the distance `R` from the vertex, with the edge
glued to itself by the half turn.** -/
def GluedCone (m : ℕ) (R : ℝ) [NeZero m] : Type := SeparationQuotient (GluedCone.Disc m R)

namespace GluedCone

variable {m : ℕ} {R : ℝ} [NeZero m]

instance : MetricSpace (GluedCone m R) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (Disc m R)))

instance : MeasurableSpace (GluedCone m R) := borel _

instance : BorelSpace (GluedCone m R) := ⟨rfl⟩

variable [Fact (0 < R)]

variable (m R) in
/-- The image of a point of the disc; the points outside of the disc are mapped to the vertex. -/
def mk (z : ℂ) : GluedCone m R := SeparationQuotient.mk (X := Disc m R)
  (if h : ‖z‖ ≤ R then Disc.of z h else Disc.of 0 (norm_zero.trans_le (Fact.out : 0 < R).le))

/-- The projection on the disc. -/
theorem mk_of_le {z : ℂ} (hz : ‖z‖ ≤ R) :
    mk m R z = SeparationQuotient.mk (X := Disc m R) (Disc.of z hz) := by
  rw [mk, dite_eq_left hz]

/-- The projection outside of the disc. -/
theorem mk_of_not_le {z : ℂ} (hz : ¬ ‖z‖ ≤ R) : mk m R z = SeparationQuotient.mk (X := Disc m R)
    (Disc.of 0 (norm_zero.trans_le (Fact.out : 0 < R).le)) := by
  rw [mk, dite_eq_right hz]

/-- The distance of the images of two points of the disc. -/
theorem dist_mk_mk {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    dist (mk m R z) (mk m R w) = pseudoDist m R z w := by
  rw [mk_of_le hz, mk_of_le hw]
  rfl

/-- Every point is the image of a point of the disc. -/
theorem exists_mk_eq (x : GluedCone m R) : ∃ z : ℂ, ‖z‖ ≤ R ∧ mk m R z = x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := SeparationQuotient.surjective_mk (X := Disc m R) x
  rw [mem_closedBall_zero_iff] at hz
  exact ⟨z, hz, mk_of_le hz⟩

/-- **The points that are identified.** -/
theorem mk_eq_mk_iff {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) : mk m R z = mk m R w ↔
    (∃ g ∈ rotations m, z = g * w) ∨ ‖z‖ = R ∧ ∃ h ∈ rotations (2 * m), z = h * w := by
  rw [← dist_eq_zero, dist_mk_mk hz hw]
  exact pseudoDist_eq_zero_iff (Fact.out : 0 < R).le

/-- The projection is invariant under the rotations of order `m`. -/
theorem mk_mul {g : ℂ} (hg : g ∈ rotations m) (z : ℂ) : mk m R (g * z) = mk m R z := by
  have h1 : ‖g * z‖ = ‖z‖ := by rw [norm_mul, norm_eq_one hg, one_mul]
  by_cases hz : ‖z‖ ≤ R
  · exact (mk_eq_mk_iff (h1.trans_le hz) hz).2 (.inl ⟨g, hg, rfl⟩)
  · rw [mk_of_not_le hz, mk_of_not_le (by rwa [h1])]

/-- The gluing of the edge. -/
theorem mk_mul_of_norm_eq {h z : ℂ} (hh : h ∈ rotations (2 * m)) (hz : ‖z‖ = R) :
    mk m R (h * z) = mk m R z := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have h1 : ‖h * z‖ = R := by rw [norm_mul, norm_eq_one hh, one_mul, hz]
  exact (mk_eq_mk_iff h1.le hz.le).2 (.inr ⟨h1, h, hh, rfl⟩)

/-- The projection does not increase distances. -/
theorem lipschitzOnWith_mk : LipschitzOnWith 1 (mk m R) (closedBall 0 R) :=
  LipschitzOnWith.of_dist_le_mul fun z hz w hw => by
    rw [mem_closedBall_zero_iff] at hz hw
    rw [dist_mk_mk hz hw, NNReal.coe_one, one_mul, dist_eq_norm]
    exact pseudoDist_le z w

/-- **The vertex.** -/
def vertex (m : ℕ) (R : ℝ) [NeZero m] [Fact (0 < R)] : GluedCone m R := mk m R 0

/-- The distance to the vertex. -/
theorem dist_vertex {z : ℂ} (hz : ‖z‖ ≤ R) : dist (mk m R z) (vertex m R) = ‖z‖ := by
  have hR := (Fact.out : 0 < R).le
  rw [vertex, dist_mk_mk hz (by simpa using hR)]
  refine le_antisymm (by simpa using pseudoDist_le (m := m) (R := R) z 0) (le_min ?_ ?_)
  · obtain ⟨g, -, h⟩ := exists_direct (m := m) z 0
    simp [h]
  · obtain ⟨b, h, hb, -, h1⟩ := exists_cross (m := m) hR z 0
    rw [h1, mul_zero, sub_zero, hb]
    linarith [norm_nonneg (z - b)]

instance : CompactSpace (GluedCone m R) := by
  refine ⟨?_⟩
  have h1 : mk m R '' closedBall 0 R = univ := eq_univ_of_forall fun x => by
    obtain ⟨z, hz, h⟩ := exists_mk_eq x
    exact ⟨z, mem_closedBall_zero_iff.2 hz, h⟩
  rw [← h1]
  exact (isCompact_closedBall _ _).image_of_continuousOn lipschitzOnWith_mk.continuousOn

/-- **Near a point `z ≠ 0` with `|z| < R` the space is a piece of the plane**: the projection is
isometric near `z`, and different points near `z` are not equivalent. -/
theorem exists_isometry_ball {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < R) : ∃ r > 0, ball z r ⊆ ball 0 R ∧
    ∀ x ∈ ball z r, ∀ y ∈ ball z r, dist (mk m R x) (mk m R y) = ‖x - y‖ ∧
      ∀ g ∈ rotations m, g ≠ 1 → x ≠ g * y := by
  -- the rotations `≠ 1` are not near `1`
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ g ∈ rotations m, g ≠ 1 → δ ≤ ‖1 - g‖ := by
    have h1 : (rotations m).Finite := by
      refine (Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.subset fun g hg => ?_
      exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_neZero m) _).2 hg
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ g ∈ rotations m, g ≠ 1 → δ ≤ ‖1 - g‖ := by
      refine (eventually_all_finite h1).2 fun g _ => ?_
      by_cases hg : g = 1
      · exact .of_forall fun _ h => absurd hg h
      · filter_upwards [Ioo_mem_nhdsGT (norm_sub_pos_iff.2 (Ne.symm hg))] with δ hδ _ using hδ.2.le
    obtain ⟨δ, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨δ, h4, h3⟩
  have hz1 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set r := min (δ * ‖z‖ / 4) ((R - ‖z‖) / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by linarith)
  have hr1 : r ≤ δ * ‖z‖ / 4 := min_le_left _ _
  have hr2 : r ≤ (R - ‖z‖) / 2 := min_le_right _ _
  have hsub : ball z r ⊆ ball 0 R := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' x z]
  refine ⟨r, hr0, hsub, fun x hx y hy => ?_⟩
  have hx1 := mem_ball_zero_iff.1 (hsub hx)
  have hy1 := mem_ball_zero_iff.1 (hsub hy)
  rw [mem_ball, dist_eq_norm] at hx hy
  -- other representatives are farther away
  have key (g : ℂ) (hg : g ∈ rotations m) (hg1 : g ≠ 1) : ‖x - y‖ < ‖x - g * y‖ := by
    have h2 : ‖z - g * z‖ = ‖1 - g‖ * ‖z‖ := by rw [← norm_mul, sub_mul, one_mul]
    have h3 : δ * ‖z‖ ≤ ‖z - g * z‖ := by
      rw [h2]
      exact mul_le_mul_of_nonneg_right (h1 g hg hg1) hz1.le
    have h4 : ‖z - g * z‖ ≤ ‖z - x‖ + ‖x - g * y‖ + ‖g * y - g * z‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (g * y) _).trans
        (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    have h5 : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_mul_sub_mul hg, norm_sub_rev z x] at h4
    rw [norm_sub_rev z y] at h5
    linarith
  refine ⟨?_, fun g hg hg1 h2 => ?_⟩
  · rw [dist_mk_mk hx1.le hy1.le]
    refine le_antisymm (pseudoDist_le x y) (le_min ?_ ?_)
    · obtain ⟨g, hg, h⟩ := exists_direct (m := m) x y
      rw [h]
      by_cases hg1 : g = 1
      · rw [hg1, one_mul]
      · exact (key g hg hg1).le
    · have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
      obtain ⟨b, h, hb, hh, h3⟩ := exists_cross (m := m) (Fact.out : 0 < R).le x y
      rw [h3]
      have h4 : R - ‖x‖ ≤ ‖x - b‖ := by
        rw [← hb, norm_sub_rev]
        exact norm_sub_norm_le _ _
      have h5 : R - ‖y‖ ≤ ‖b - h * y‖ := by
        have := norm_sub_norm_le b (h * y)
        rwa [hb, norm_mul, norm_eq_one hh, one_mul] at this
      have h6 : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev z y] at h6
      have h7 := norm_le_norm_add_norm_sub' x z
      have h8 := norm_le_norm_add_norm_sub' y z
      linarith
  · have h3 := key g hg hg1
    rw [← h2, sub_self, norm_zero] at h3
    exact absurd h3 (not_lt.2 (norm_nonneg _))

end GluedCone

end
