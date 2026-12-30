/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCohomology
import Geomlib.Sheaves.ConicLocalSystem
import Geomlib.Sheaves.TopologicalConeExamples
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The cohomology of the circle, from a covering by three arcs

The circle `ℝ / ℤ` is the union of the three arcs with the midpoints `0`, `1/3`, `2/3` and the
length `1/3`. They are cones, the intersection of two of them is a point, and the nerve is the
boundary of a triangle. So the cohomology of the circle with coefficients in a sheaf that is conic
for the covering is the cohomology of this simplicial complex, with coefficients in a diagram. We
compute it for the constant sheaf `ℚ`, and for the locally constant sheaf of rank `1` that is given
by the diagram `FaceDiagram.Triangle.diagram t`. In this diagram one of the six maps is the
multiplication by `t`, the other five are the identity.

## Main definitions

* `ConicCover.Circle.arc`: the closed ball of radius `δ < 1/2` in the circle, as a cone.
* `ConicCover.Circle.cover`: the covering by three arcs, `ConicCover.Circle.triangleCover`: the
  same covering, indexed by the faces of the boundary of a triangle.
* `ConicCover.Circle.twisted t`: the sheaf given by the diagram `FaceDiagram.Triangle.diagram t`.

## Main results

* `ConicCover.Circle.nerve_arcSet`: the nerve is the boundary of a triangle.
* `ConicCover.Circle.nonempty_ext_const_zero_equiv`,
  `ConicCover.Circle.nonempty_ext_const_one_equiv`, `ConicCover.Circle.ext_eq_zero_of_two_le`: the
  cohomology of the circle with coefficients `ℚ` is `ℚ` in the degrees `0` and `1` and zero in the
  other degrees.
* `ConicCover.Circle.exists_pullback_twisted_iso`: the sheaf `twisted t` is locally constant of rank
  `1`, for `t ≠ 0`.
* `ConicCover.Circle.ext_twisted_eq_zero`: for `t ≠ 0, 1` the cohomology with coefficients in the
  sheaf `twisted t` is zero in all degrees. So the sheaf is not constant.
-/

open CategoryTheory Limits TopologicalSpace Topology Abelian Finset

namespace ConicCover.Circle

open ModuleSheaf TopologicalCone FaceDiagram

/-- The circle `ℝ / ℤ`. -/
abbrev T : TopCat.{0} := TopCat.of UnitAddCircle

/-! ### Arcs -/

/-- The representative of a point of `ℝ / ℤ` in `(-1/2, 1/2]`. -/
noncomputable def rep (u : UnitAddCircle) : ℝ := AddCircle.equivIoc 1 (-1 / 2) u

theorem rep_mem (u : UnitAddCircle) : rep u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
  have h := (AddCircle.equivIoc 1 (-1 / 2 : ℝ) u).2
  exact ⟨h.1, h.2.trans (by norm_num)⟩

theorem coe_rep (u : UnitAddCircle) : (rep u : UnitAddCircle) = u :=
  (AddCircle.equivIoc 1 (-1 / 2 : ℝ)).symm_apply_apply u

theorem rep_coe {s : ℝ} (h : |s| < 1 / 2) : rep (s : UnitAddCircle) = s :=
  AddCircle.equivIoc_coe_of_mem ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩

theorem norm_coe {s : ℝ} (h : |s| ≤ 1 / 2) : ‖(s : UnitAddCircle)‖ = |s| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rwa [abs_one])

theorem norm_eq_abs_rep (u : UnitAddCircle) : ‖u‖ = |rep u| := by
  have h := norm_coe (s := rep u) (abs_le.2 ⟨by linarith [(rep_mem u).1], (rep_mem u).2⟩)
  rwa [coe_rep] at h

theorem continuousAt_rep {u : UnitAddCircle} (h : ‖u‖ < 1 / 2) : ContinuousAt rep u := by
  refine continuousAt_subtypeVal.comp (AddCircle.continuousAt_equivIoc 1 (-1 / 2) fun h' => ?_)
  rw [h', norm_coe (by rw [abs_le]; constructor <;> norm_num)] at h
  norm_num [abs_div] at h

section Arc

variable (m : UnitAddCircle) {δ : ℝ}

/-- The point of the arc between `m` and `b` that divides it in the ratio `t`. -/
noncomputable def arcPoint (x : Metric.sphere m δ × unitInterval) : UnitAddCircle :=
  m + ((x.2 * rep (x.1 - m) : ℝ) : UnitAddCircle)

theorem abs_mul_rep (x : Metric.sphere m δ × unitInterval) :
    |(x.2 : ℝ) * rep (x.1 - m)| = x.2 * δ := by
  rw [abs_mul, abs_of_nonneg x.2.2.1, ← norm_eq_abs_rep, mem_sphere_iff_norm.1 x.1.2]

variable {m} (h₀ : 0 < δ) (h : δ < 1 / 2)
include h₀ h

theorem abs_mul_rep_lt (x : Metric.sphere m δ × unitInterval) :
    |(x.2 : ℝ) * rep (x.1 - m)| < 1 / 2 := by
  rw [abs_mul_rep]
  nlinarith [x.2.2.1, x.2.2.2]

theorem norm_arcPoint_sub (x : Metric.sphere m δ × unitInterval) :
    ‖arcPoint m x - m‖ = x.2 * δ := by
  rw [arcPoint, add_sub_cancel_left, norm_coe (abs_mul_rep_lt h₀ h x).le, abs_mul_rep]

omit h₀ in
theorem continuous_arcPoint : Continuous (arcPoint (δ := δ) m) := by
  have h1 : Continuous fun b : Metric.sphere m δ => rep (b - m) :=
    continuous_iff_continuousAt.2 fun b => ContinuousAt.comp (g := rep)
      (continuousAt_rep ((mem_sphere_iff_norm.1 b.2).trans_lt h)) (by fun_prop)
  exact continuous_const.add ((AddCircle.continuous_mk' 1).comp
    ((continuous_subtypeVal.comp continuous_snd).mul (h1.comp continuous_fst)))

theorem arcPoint_injective (x y : Metric.sphere m δ × unitInterval) (hx : x.2 ≠ 0)
    (hxy : arcPoint m x = arcPoint m y) : x = y := by
  have h1 : x.2 = y.2 := by
    have h2 := (norm_arcPoint_sub h₀ h x).symm.trans
      ((congrArg (‖· - m‖) hxy).trans (norm_arcPoint_sub h₀ h y))
    exact Subtype.ext (mul_right_cancel₀ h₀.ne' h2)
  have h2 := congrArg rep (add_left_cancel hxy)
  rw [rep_coe (abs_mul_rep_lt h₀ h x), rep_coe (abs_mul_rep_lt h₀ h y), h1] at h2
  have h3 := congrArg ((↑) : ℝ → UnitAddCircle)
    (mul_left_cancel₀ (fun h' => hx (h1.trans (Subtype.ext h'))) h2)
  rw [coe_rep, coe_rep] at h3
  exact Prod.ext (Subtype.ext (sub_left_injective h3)) h1

variable (m) in
/-- **An arc is a cone.** The points at a distance `≤ δ` from `m`, for `0 < δ < 1/2`, are a cone
with the vertex `m`. The base consists of the points at the distance `δ`, the two end points. -/
noncomputable def arc : TopologicalCone T :=
  ofContinuous (X := T) m (Metric.sphere m δ) (isCompact_sphere m δ) (arcPoint m)
    (continuous_arcPoint h) (fun b => by simp [arcPoint])
    (fun b => by simp [arcPoint, coe_rep])
    (fun x y hx _ hxy => arcPoint_injective h₀ h x y hx hxy) fun x hx hxm => by
      have h1 := norm_arcPoint_sub h₀ h x
      rw [show arcPoint m x = m from hxm, sub_self, norm_zero] at h1
      exact hx (Subtype.ext ((mul_eq_zero.1 h1.symm).resolve_right h₀.ne'))

theorem mem_carrier_arc {x : UnitAddCircle} :
    (x : T) ∈ (arc m h₀ h).carrier ↔ ‖x - m‖ ≤ δ := by
  constructor
  · rintro (rfl | ⟨y, rfl⟩)
    · rw [sub_self, norm_zero]
      exact h₀.le
    · refine (norm_arcPoint_sub h₀ h y).trans_le ?_
      nlinarith [y.2.2.2]
  · intro hx
    by_cases hm : x = m
    · exact .inl hm
    refine .inr ?_
    have h1 : 0 < ‖x - m‖ := norm_pos_iff.2 (sub_ne_zero.2 hm)
    have h2 : |δ / ‖x - m‖ * rep (x - m)| = δ := by
      rw [abs_mul, ← norm_eq_abs_rep, abs_of_pos (by positivity), div_mul_cancel₀ _ h1.ne']
    let b : UnitAddCircle := m + ((δ / ‖x - m‖ * rep (x - m) : ℝ) : UnitAddCircle)
    have hb : b - m = ((δ / ‖x - m‖ * rep (x - m) : ℝ) : UnitAddCircle) := add_sub_cancel_left _ _
    refine ⟨(⟨b, mem_sphere_iff_norm.2 ?_⟩, ⟨‖x - m‖ / δ, by positivity, (div_le_one h₀).2 hx⟩), ?_⟩
    · rw [hb, norm_coe (h2.trans_lt h).le, h2]
    · change m + ((‖x - m‖ / δ * rep (b - m) : ℝ) : UnitAddCircle) = x
      rw [hb, rep_coe (h2.trans_lt h), ← mul_assoc, div_mul_div_cancel₀ h₀.ne', div_self h1.ne',
        one_mul, coe_rep, add_sub_cancel]

end Arc

/-! ### Three arcs -/

theorem norm_coe_of_int {s : ℝ} (n : ℤ) (h : |s - n| ≤ 1 / 2) :
    ‖(s : UnitAddCircle)‖ = |s - n| := by
  rw [← norm_coe h, AddCircle.coe_sub,
    (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := (n : ℝ))).2 ⟨n, by simp⟩, sub_zero]

/-- The three arcs of `ℝ / ℤ`: the points at a distance `≤ 1/6` from `0`, `1/3` and `2/3`. -/
def arcSet (a : Fin 3) : Set T :=
  {x | ‖(x : UnitAddCircle) - ((a / 3 : ℝ) : UnitAddCircle)‖ ≤ 1 / 6}

section Coordinate

variable {s : ℝ} (hs : s ∈ Set.Ico (-1 / 6 : ℝ) (5 / 6))
include hs

theorem norm_sub_zero : ‖(s : UnitAddCircle) - (((0 : Fin 3) / 3 : ℝ) : UnitAddCircle)‖ =
    if s ≤ 1 / 2 then |s| else |s - 1| := by
  obtain ⟨h1, h2⟩ := hs
  rw [← AddCircle.coe_sub]
  split_ifs with h
  · rw [norm_coe_of_int 0] <;> norm_num
    exact abs_le.2 ⟨by linarith, h⟩
  · rw [norm_coe_of_int 1] <;> norm_num
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem norm_sub_one : ‖(s : UnitAddCircle) - (((1 : Fin 3) / 3 : ℝ) : UnitAddCircle)‖ =
    |s - 1 / 3| := by
  obtain ⟨h1, h2⟩ := hs
  rw [← AddCircle.coe_sub]
  rw [norm_coe_of_int 0] <;> norm_num
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem norm_sub_two : ‖(s : UnitAddCircle) - (((2 : Fin 3) / 3 : ℝ) : UnitAddCircle)‖ =
    if s ≤ 1 / 6 then |s + 1 / 3| else |s - 2 / 3| := by
  obtain ⟨h1, h2⟩ := hs
  rw [← AddCircle.coe_sub]
  split_ifs with h
  · rw [norm_coe_of_int (-1)] <;> norm_num
    · ring_nf
    · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [norm_coe_of_int 0] <;> norm_num
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem mem_arcSet_zero : (s : UnitAddCircle) ∈ arcSet 0 ↔ s ≤ 1 / 6 := by
  refine (congrArg (· ≤ (1 / 6 : ℝ)) (norm_sub_zero hs)).to_iff.trans ?_
  obtain ⟨h1, h2⟩ := hs
  split_ifs <;> rw [abs_le] <;> grind

theorem mem_arcSet_one : (s : UnitAddCircle) ∈ arcSet 1 ↔ 1 / 6 ≤ s ∧ s ≤ 1 / 2 := by
  refine (congrArg (· ≤ (1 / 6 : ℝ)) (norm_sub_one hs)).to_iff.trans ?_
  rw [abs_le]
  grind

theorem mem_arcSet_two : (s : UnitAddCircle) ∈ arcSet 2 ↔ 1 / 2 ≤ s ∨ s = -1 / 6 := by
  refine (congrArg (· ≤ (1 / 6 : ℝ)) (norm_sub_two hs)).to_iff.trans ?_
  obtain ⟨h1, h2⟩ := hs
  split_ifs <;> rw [abs_le] <;> grind

theorem mem_sphere_zero : (s : UnitAddCircle) ∈
    Metric.sphere (((0 : Fin 3) / 3 : ℝ) : UnitAddCircle) (1 / 6) ↔ s = 1 / 6 ∨ s = -1 / 6 := by
  rw [mem_sphere_iff_norm, norm_sub_zero hs]
  obtain ⟨h1, h2⟩ := hs
  split_ifs <;> rw [abs_eq (by norm_num)] <;> grind

theorem mem_sphere_one : (s : UnitAddCircle) ∈
    Metric.sphere (((1 : Fin 3) / 3 : ℝ) : UnitAddCircle) (1 / 6) ↔ s = 1 / 6 ∨ s = 1 / 2 := by
  rw [mem_sphere_iff_norm, norm_sub_one hs, abs_eq (by norm_num)]
  grind

theorem mem_sphere_two : (s : UnitAddCircle) ∈
    Metric.sphere (((2 : Fin 3) / 3 : ℝ) : UnitAddCircle) (1 / 6) ↔ s = 1 / 2 ∨ s = -1 / 6 := by
  rw [mem_sphere_iff_norm, norm_sub_two hs]
  obtain ⟨h1, h2⟩ := hs
  split_ifs <;> rw [abs_eq (by norm_num)] <;> grind

theorem coe_eq_coe_iff {s' : ℝ} (hs' : s' ∈ Set.Ico (-1 / 6 : ℝ) (5 / 6)) :
    (s : UnitAddCircle) = (s' : UnitAddCircle) ↔ s = s' :=
  AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (-1 / 6 : ℝ))
    ⟨hs.1, hs.2.trans_le (by norm_num)⟩ ⟨hs'.1, hs'.2.trans_le (by norm_num)⟩

end Coordinate

theorem exists_coe_eq (x : UnitAddCircle) :
    ∃ s ∈ Set.Ico (-1 / 6 : ℝ) (5 / 6), (s : UnitAddCircle) = x := by
  have h := (AddCircle.equivIco 1 (-1 / 6 : ℝ) x).2
  exact ⟨_, ⟨h.1, h.2.trans_le (by norm_num)⟩,
    (AddCircle.equivIco 1 (-1 / 6 : ℝ)).symm_apply_apply x⟩

theorem exists_fin_three {p : Fin 3 → Prop} : (∃ a, p a) ↔ p 0 ∨ p 1 ∨ p 2 := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun h => ?_⟩
  · fin_cases a
    exacts [.inl ha, .inr (.inl ha), .inr (.inr ha)]
  · obtain h | h | h := h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- The arc number `a` as a cone. The vertex is the midpoint. -/
noncomputable def arcCone (a : Fin 3) : TopologicalCone T :=
  arc ((a / 3 : ℝ) : UnitAddCircle) (δ := 1 / 6) (by norm_num) (by norm_num)

/-- The intersections of the three arcs as cones. The intersection of two arcs is a point. -/
noncomputable def cone (J : Finset (Fin 3)) : TopologicalCone T :=
  if J = {0} then arcCone 0 else if J = {1} then arcCone 1 else if J = {2} then arcCone 2 else
    point (X := T) (((if J = {0, 1} then 1 / 6 else if J = {1, 2} then 1 / 2 else -1 / 6 : ℝ) :
      UnitAddCircle)) isClosed_singleton

theorem faces_cases (J : Finset (Fin 3)) (h : J.Nonempty) (h' : J ≠ univ) :
    J = {0} ∨ J = {1} ∨ J = {2} ∨ J = {0, 1} ∨ J = {1, 2} ∨ J = {0, 2} := by
  decide +revert

theorem mem_carrier_arcCone (a : Fin 3) (x : T) : x ∈ (arcCone a).carrier ↔ x ∈ arcSet a :=
  mem_carrier_arc _ _

/-- No point lies in all three arcs. -/
theorem ne_univ_of_mem {J : Finset (Fin 3)} {x : T} (h : ∀ a ∈ J, x ∈ arcSet a) : J ≠ univ := by
  rintro rfl
  obtain ⟨s, hs, rfl⟩ := exists_coe_eq x
  have h0 := (mem_arcSet_zero hs).1 (h 0 (mem_univ _))
  have h1 := (mem_arcSet_one hs).1 (h 1 (mem_univ _))
  have h2 := (mem_arcSet_two hs).1 (h 2 (mem_univ _))
  grind

theorem mem_carrier_cone_of_ne {J : Finset (Fin 3)} (h : J.Nonempty) (h' : J ≠ univ) (x : T) :
    x ∈ (cone J).carrier ↔ ∀ a ∈ J, x ∈ arcSet a := by
  have h6 : (1 / 6 : ℝ) ∈ Set.Ico (-1 / 6 : ℝ) (5 / 6) := by constructor <;> norm_num
  have h2 : (1 / 2 : ℝ) ∈ Set.Ico (-1 / 6 : ℝ) (5 / 6) := by constructor <;> norm_num
  have h6' : (-1 / 6 : ℝ) ∈ Set.Ico (-1 / 6 : ℝ) (5 / 6) := by constructor <;> norm_num
  obtain rfl | rfl | rfl | rfl | rfl | rfl := faces_cases J h h'
  · simp only [mem_singleton, forall_eq]
    exact mem_carrier_arcCone 0 x
  · simp only [mem_singleton, forall_eq]
    exact mem_carrier_arcCone 1 x
  · simp only [mem_singleton, forall_eq]
    exact mem_carrier_arcCone 2 x
  all_goals
    obtain ⟨s, hs, rfl⟩ := exists_coe_eq x
    simp only [forall_mem_insert, mem_singleton, forall_eq]
  · refine (coe_eq_coe_iff hs h6).trans ?_
    rw [mem_arcSet_zero hs, mem_arcSet_one hs]
    grind
  · refine (coe_eq_coe_iff hs h2).trans ?_
    rw [mem_arcSet_one hs, mem_arcSet_two hs]
    grind
  · refine (coe_eq_coe_iff hs h6').trans ?_
    rw [mem_arcSet_zero hs, mem_arcSet_two hs]
    obtain ⟨h1, h2⟩ := hs
    grind

theorem exists_mem_arcSet (x : T) : ∃ a, x ∈ arcSet a := by
  obtain ⟨s, hs, rfl⟩ := exists_coe_eq x
  rw [exists_fin_three, mem_arcSet_zero hs, mem_arcSet_one hs, mem_arcSet_two hs]
  grind

/-- **The nerve** of the covering is the boundary of a triangle. -/
theorem nerve_arcSet : nerve arcSet = Triangle.boundary := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun J => ?_)
  exact ⟨fun ⟨h, _, hx⟩ => ⟨h, ne_univ_of_mem hx⟩, fun ⟨h, h'⟩ =>
    ⟨h, (cone J).vertex, (mem_carrier_cone_of_ne h h' _).1 (cone J).vertex_mem⟩⟩

theorem mem_carrier_cone (J : (nerve arcSet).faces) (x : T) :
    x ∈ (cone J.1).carrier ↔ ∀ a ∈ J.1, x ∈ arcSet a :=
  mem_carrier_cone_of_ne J.2.1 (ne_univ_of_mem J.2.2.choose_spec) x

theorem mem_base_cone (J : (nerve arcSet).faces) (x : T) :
    x ∈ (cone J.1).base ↔ (∀ a ∈ J.1, x ∈ arcSet a) ∧ ∃ a ∉ J.1, x ∈ arcSet a := by
  have h (J : Finset (Fin 3)) (hJ : ∃ a b, a ≠ b ∧ J = {a, b}) : (cone J).base = ∅ := by
    have h1 : ∀ J : Finset (Fin 3), (∃ a b, a ≠ b ∧ J = {a, b}) → J ≠ {0} ∧ J ≠ {1} ∧ J ≠ {2} := by
      decide
    obtain ⟨h1, h2, h3⟩ := h1 J hJ
    rw [cone, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    rfl
  have h' (h1 : ∃ a b, a ≠ b ∧ J.1 = {a, b}) :
      x ∈ (cone J.1).base ↔ (∀ a ∈ J.1, x ∈ arcSet a) ∧ ∃ a ∉ J.1, x ∈ arcSet a := by
    rw [h _ h1]
    refine iff_of_false (fun h => h) fun ⟨h2, c, hc, h3⟩ => ?_
    refine ne_univ_of_mem (J := insert c J.1) (forall_mem_insert _ _ _ |>.2 ⟨h3, h2⟩) ?_
    have h4 : ∀ J : Finset (Fin 3), (∃ a b, a ≠ b ∧ J = {a, b}) → ∀ c ∉ J, insert c J = univ := by
      decide
    exact h4 _ h1 c hc
  obtain ⟨s, hs, rfl⟩ := exists_coe_eq x
  obtain h1 | h1 | h1 | h1 | h1 | h1 := faces_cases J.1 J.2.1 (ne_univ_of_mem J.2.2.choose_spec)
  · rw [h1, exists_fin_three]
    simp only [mem_singleton, forall_eq]
    refine (mem_sphere_zero hs).trans ?_
    rw [mem_arcSet_zero hs, mem_arcSet_one hs, mem_arcSet_two hs]
    grind
  · rw [h1, exists_fin_three]
    simp only [mem_singleton, forall_eq]
    refine (mem_sphere_one hs).trans ?_
    rw [mem_arcSet_zero hs, mem_arcSet_one hs, mem_arcSet_two hs]
    grind
  · rw [h1, exists_fin_three]
    simp only [mem_singleton, forall_eq]
    refine (mem_sphere_two hs).trans ?_
    rw [mem_arcSet_zero hs, mem_arcSet_one hs, mem_arcSet_two hs]
    obtain ⟨h3, h4⟩ := hs
    grind
  exacts [h' ⟨0, 1, by decide, h1⟩, h' ⟨1, 2, by decide, h1⟩, h' ⟨0, 2, by decide, h1⟩]

/-- **Example** for `ConicCover.ofFamily`. The covering of the circle by three arcs. The nerve is
the boundary of a triangle. -/
noncomputable def cover : ConicCover (nerve arcSet).faces T :=
  ofFamily arcSet exists_mem_arcSet (fun J => cone J.1) mem_carrier_cone (fun _ => ⊥)
    (fun J x => (or_iff_left fun h => h).trans (mem_base_cone J x)) fun _ _ _ _ h => h.elim

/-- The covering of the circle by three arcs, indexed by the faces of the boundary of a triangle. -/
noncomputable def triangleCover : ConicCover Triangle.boundary.faces T :=
  cover.reindex (Set.orderIsoOfEq _ _ (congrArg (·.faces) nerve_arcSet))

/-! ### The cohomology with constant coefficients -/

/-- The constant sheaf `ℚ` on the circle. -/
noncomputable abbrev constQ : ModuleSheaf ℚ T := (const ℚ T).obj (.of ℚ ℚ)

/-- The diagram without a twist is the constant diagram. -/
noncomputable def constDiagramIso : constDiagram ℚ Triangle.boundary ≅ Triangle.diagram 1 :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {I J} _ => ModuleCat.hom_ext <| LinearMap.ext <|
    show ∀ c : ℚ, c = Triangle.weight 1 I J * c from fun c => by simp [Triangle.weight]

theorem nonempty_ext_const_zero_equiv : Nonempty (Ext.{0} constQ constQ 0 ≃ₗ[ℚ] ℚ) := by
  have : Injective (ModuleCat.of ℚ ℚ) := injective_of_isSemisimpleRing _
  obtain ⟨e⟩ := Triangle.homology_zero_diagram
  exact ⟨(nerveHomologyEquiv triangleCover ℚ 0).symm ≪≫ₗ ((HomologicalComplex.homologyFunctor _ _
    0).mapIso (cechFunctor.mapIso constDiagramIso)).toLinearEquiv ≪≫ₗ e⟩

/-- **Example** for `ConicCover.nerveHomologyEquiv`: `H¹(S¹; ℚ) = ℚ`. -/
theorem nonempty_ext_const_one_equiv : Nonempty (Ext.{0} constQ constQ 1 ≃ₗ[ℚ] ℚ) := by
  have : Injective (ModuleCat.of ℚ ℚ) := injective_of_isSemisimpleRing _
  obtain ⟨e⟩ := Triangle.homology_one_diagram
  exact ⟨(nerveHomologyEquiv triangleCover ℚ 1).symm ≪≫ₗ ((HomologicalComplex.homologyFunctor _ _
    1).mapIso (cechFunctor.mapIso constDiagramIso)).toLinearEquiv ≪≫ₗ e⟩

/-- For every sheaf that is conic for the covering the cohomology in the degrees `n ≥ 2` is
zero. -/
theorem ext_eq_zero_of_two_le {F : ModuleSheaf ℚ T} (hF : triangleCover.isConic ℚ F) {n : ℕ}
    (hn : 2 ≤ n) (a : Ext.{0} constQ F n) : a = 0 := by
  let M := SheafModel.ofIsConic hF
  have (J : _) : Injective (M.diagram.obj J) := injective_of_isSemisimpleRing _
  have h : (cechFunctor.obj M.diagram).ExactAt n := by
    refine exactAt_cechFunctor_iff.2 fun m hm _ => ⟨0, Submodule.zero_mem _, ?_⟩
    refine (map_zero _).trans (funext fun J => (mem_cochains_iff.1 hm J fun h => ?_).symm)
    have h1 : ∀ J : Finset (Fin 3), J ≠ univ → #J ≤ 2 := by decide
    have h2 := h1 J.1 J.2.2
    rw [dim] at h
    omega
  have h' := ModuleCat.subsingleton_of_isZero h.isZero_homology
  exact (cechHomologyEquiv hF M n).symm.injective (Subsingleton.elim _ _)

/-! ### The cohomology with a twist -/

/-- The maps of the diagram with the twist `t ≠ 0` are isomorphisms. -/
theorem isIso_diagram_map {t : ℚ} (ht : t ≠ 0) ⦃I J : Triangle.boundary.faces⦄ (f : I ⟶ J) :
    IsIso ((Triangle.diagram t).map f) := by
  have h : Triangle.weight t I J ≠ 0 := by
    unfold Triangle.weight
    split_ifs
    exacts [ht, one_ne_zero]
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨mul_right_injective₀ h, fun c => ⟨_, mul_inv_cancel_left₀ h c⟩⟩

/-- **The sheaf on the circle with a twist** `t`: we glue the constant sheaves `ℚ` on the three
arcs, with the number `t` at one of the three common points and `1` at the other two. -/
noncomputable def twisted (t : ℚ) : ModuleSheaf ℚ T :=
  triangleCover.localSystem (Triangle.diagram t)

/-- The sheaf with the twist `t ≠ 0` is locally constant of rank `1`. -/
theorem exists_pullback_twisted_iso {t : ℚ} (ht : t ≠ 0) (x : T) : ∃ U : Opens T, x ∈ U ∧
    Nonempty ((ModuleSheaf.pullback ℚ (openIncl U)).obj (twisted t) ≅
      (const ℚ (TopCat.of U)).obj (.of ℚ ℚ)) :=
  triangleCover.exists_pullback_localSystem_iso (isIso_diagram_map ht) x

/-- **Example** for `ConicCover.cechHomologyEquiv` and `ConicCover.localSystem`. If `t ≠ 1`,
then the cohomology of the circle with coefficients in the locally constant sheaf of rank `1` with
the twist `t` is zero in all degrees. -/
theorem ext_twisted_eq_zero {t : ℚ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) {n : ℕ}
    (a : Ext.{0} constQ (twisted t) n) : a = 0 := by
  let M := SheafModel.ofLocalSystem triangleCover (isIso_diagram_map h₀)
  have (J : _) : Injective (M.diagram.obj J) := injective_of_isSemisimpleRing _
  have h := ModuleCat.subsingleton_of_isZero (Triangle.acyclic_diagram h₁ n).isZero_homology
  exact (cechHomologyEquiv (triangleCover.isConic_localSystem (isIso_diagram_map h₀)) M
    n).symm.injective (@Subsingleton.elim _ h _ _)

/-- The sheaf with the twist `t ≠ 1` is not isomorphic to the constant sheaf. -/
theorem not_nonempty_constQ_iso_twisted {t : ℚ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    ¬ Nonempty (constQ ≅ twisted t) := fun ⟨e⟩ => by
  have h : e.hom = 0 := (Ext.mk₀_eq_zero_iff _).1 (ext_twisted_eq_zero h₀ h₁ _)
  have h' : IsZero constQ := (IsZero.iff_id_eq_zero _).2 (by rw [← e.hom_inv_id, h, zero_comp])
  have h2 := ModuleCat.subsingleton_of_isZero (((stalk ℚ (0 : UnitAddCircle)).map_isZero h').of_iso
    ((constStalkIso ℚ (X := T) (0 : UnitAddCircle)).app (.of ℚ ℚ)).symm)
  exact not_subsingleton ℚ h2

end ConicCover.Circle
