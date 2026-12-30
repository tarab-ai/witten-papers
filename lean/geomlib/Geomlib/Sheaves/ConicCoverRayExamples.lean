/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCoverExamples

/-!
# An example with a wall that contains a ray

We look at the interval `[0, 1]` as a cone with the vertex `1/2` and the base `{0, 1}`, together
with the half `[1/2, 1]`, which is a cone with the vertex `1/2` and the base `{1}`, and the two
points `0` and `1`. The boundary of `[0, 1]` in this covering is `[1/2, 1] ∪ {0}`. It is the union
of the base and of the wall `[1/2, 1]`, and this wall consists of the vertex and one of the two
rays.

## Main definitions

* `ConicCover.RayWall.cover`: the covering.
* `ConicCover.RayWall.leftHalfOpen`: the sheaf on `[0, 1]` that is `k` on `[0, 1/2)` and zero on
  `[1/2, 1]`.

## Main results

* `ConicCover.RayWall.nonempty_ext_equiv`, `ConicCover.RayWall.ext_eq_zero`: the extensions of the
  sheaf that is `k` at the point `1/2` by the sheaf `leftHalfOpen k`, from this covering.
-/

open CategoryTheory Limits TopologicalSpace Topology Abelian Finset LinearMap

universe w u

/-! ### The covering -/

namespace ConicCover.RayWall

open unitInterval (half)
open ModuleSheaf ModuleSheaf.Interval TopologicalCone FaceDiagram ConicCover.Halves

/-- The point `(1 - t) / 2 + t b` of `[0, 1]`. -/
noncomputable def segmentPoint (b t : unitInterval) : I :=
  (⟨(1 - t) / 2 + t * b, by
    have h1 := b.2.1
    have h2 := t.2.1
    have h3 := t.2.2
    have h4 := mul_nonneg h2 h1
    linarith, by
    have h1 := mul_le_of_le_one_right t.2.1 b.2.2
    linarith [t.2.2]⟩ : unitInterval)

theorem coe_segmentPoint (b t : unitInterval) :
    ((segmentPoint b t : unitInterval) : ℝ) = (1 - t) / 2 + t * b := rfl

theorem coe_segmentPoint_zero (t : unitInterval) :
    ((segmentPoint 0 t : unitInterval) : ℝ) = (1 - t) / 2 := by
  simp [coe_segmentPoint]

theorem coe_segmentPoint_one (t : unitInterval) :
    ((segmentPoint 1 t : unitInterval) : ℝ) = (1 + t) / 2 := by
  rw [coe_segmentPoint, Set.Icc.coe_one]
  ring

/-- The segment `[0, 1]` as a cone with the vertex `1/2` and the base `{0, 1}`. -/
noncomputable def wholeCone : TopologicalCone I :=
  ofContinuous (X := I) half {(0 : unitInterval), (1 : unitInterval)} (Set.toFinite _).isCompact
    (fun x => segmentPoint x.1 x.2)
    (Continuous.subtype_mk (by fun_prop) _)
    (fun b => Subtype.ext (by rw [coe_segmentPoint]; simp))
    (fun b => Subtype.ext (by rw [coe_segmentPoint]; simp))
    (by
      rintro ⟨⟨b, hb⟩, t⟩ ⟨⟨b', hb'⟩, t'⟩ ht ht' h
      have h1 := congrArg (Subtype.val : unitInterval → ℝ) h
      have h2 : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 ht
      have h3 : (0 : ℝ) < t' := unitInterval.pos_iff_ne_zero.2 ht'
      obtain rfl | rfl := hb <;> obtain rfl | rfl := hb' <;>
        simp only [coe_segmentPoint_zero, coe_segmentPoint_one] at h1
      · exact Prod.ext rfl (Subtype.ext (by dsimp only; linarith))
      · linarith
      · linarith
      · exact Prod.ext rfl (Subtype.ext (by dsimp only; linarith)))
    (by
      rintro ⟨⟨b, hb⟩, t⟩ ht h
      have h1 : ((segmentPoint b t : unitInterval) : ℝ) = 1 / 2 :=
        congrArg (Subtype.val : unitInterval → ℝ) h
      have h2 : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 ht
      obtain rfl | rfl := hb <;>
        simp only [coe_segmentPoint_zero, coe_segmentPoint_one] at h1 <;> linarith)

theorem mem_carrier_wholeCone (x : unitInterval) : (x : I) ∈ wholeCone.carrier := by
  have h0 := x.2.1
  have h1 := x.2.2
  obtain h | h := le_total (x : ℝ) (1 / 2)
  · exact .inr ⟨(⟨(0 : unitInterval), .inl rfl⟩, ⟨1 - 2 * x, by linarith, by linarith⟩),
      Subtype.ext ((coe_segmentPoint_zero _).trans (by dsimp only; ring))⟩
  · exact .inr ⟨(⟨(1 : unitInterval), .inr rfl⟩, ⟨2 * x - 1, by linarith, by linarith⟩),
      Subtype.ext ((coe_segmentPoint_one _).trans (by dsimp only; ring))⟩

/-- The ray to the point `1` lies in `[1/2, 1]`, the ray to the point `0` does not meet it. -/
theorem half_le_ray_wholeCone_iff (b : wholeCone.base) (t) :
    half ≤ (wholeCone.ray (b, t) : unitInterval) ↔ (b : I) = (1 : unitInterval) := by
  obtain ⟨b, hb⟩ := b
  have h2 := t.2.1
  rw [← Subtype.coe_le_coe]
  obtain rfl | rfl := hb
  · refine iff_of_false (fun h => ?_) (zero_ne_one (α := unitInterval))
    have h1 : (1 / 2 : ℝ) ≤ (1 - t) / 2 := h.trans_eq (coe_segmentPoint_zero _)
    linarith
  · refine iff_of_true (le_of_le_of_eq ?_ (coe_segmentPoint_one _).symm) rfl
    change (1 / 2 : ℝ) ≤ (1 + t) / 2
    linarith

/-- The index set: the subsets of `{0, 1}`, and `{2}`. -/
def S : Set (Finset (Fin 3)) := {J | 2 ∈ J → J = {2}}

instance : DecidablePred (· ∈ S) := fun J => inferInstanceAs (Decidable (2 ∈ J → J = {2}))

instance : S.OrdConnected := by
  have h : ∀ J J' L : Finset (Fin 3), J ∈ S → J' ∈ S → J ⊆ L → L ⊆ J' → L ∈ S := by decide
  exact ⟨fun J hJ J' hJ' L hL => h J J' L hJ hJ' hL.1 hL.2⟩

theorem cases (J : S) : J.1 = ∅ ∨ J.1 = {0} ∨ J.1 = {1} ∨ J.1 = {0, 1} ∨ J.1 = {2} := by
  revert J
  decide

/-- The sets `[0, 1]`, `[1/2, 1]`, `{1}`, `{1}`, `{0}` as cones. The vertex of `[0, 1]` and of
`[1/2, 1]` is `1/2`. -/
noncomputable def cone (J : Finset (Fin 3)) : TopologicalCone I :=
  if 2 ∈ J then point (X := I) 0 isClosed_singleton else
    if 1 ∈ J then point (X := I) 1 isClosed_singleton else
      if 0 ∈ J then ofSegment half 1 half_ne_one else wholeCone

theorem cone_empty : cone ∅ = wholeCone := by
  rw [cone, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

theorem cone_zero : cone {0} = ofSegment half 1 half_ne_one := by
  rw [cone, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]

theorem cone_one : cone {1} = point (X := I) 1 isClosed_singleton := by
  rw [cone, ite_eq_right (by decide), ite_eq_left (by decide)]

theorem cone_zero_one : cone {0, 1} = point (X := I) 1 isClosed_singleton := by
  rw [cone, ite_eq_right (by decide), ite_eq_left (by decide)]

theorem cone_two : cone {2} = point (X := I) 0 isClosed_singleton := by
  rw [cone, ite_eq_left (by decide)]

open Classical in
/-- The greatest `J` such that `x ∈ A_J`. -/
noncomputable def index (x : I) : S :=
  if x = (0 : unitInterval) then ⟨{2}, by decide⟩ else
    if x = (1 : unitInterval) then ⟨{0, 1}, by decide⟩ else
      if half ≤ (x : unitInterval) then ⟨{0}, by decide⟩ else ⟨∅, by decide⟩

/-- The walls of `[0, 1]` and of the first of the two sets `{1}` are `[1/2, 1]` and `{1}`, the other
walls are empty. -/
noncomputable def wall (J : Finset (Fin 3)) : Closeds I :=
  if J = ∅ then ⟨Set.Ici half, isClosed_Ici⟩ else if J = {1} then pt 1 else ⊥

theorem mem_carrier_cone_iff (J : S) (x : I) : x ∈ (cone J.1).carrier ↔ J ≤ index x := by
  obtain ⟨J, hJ⟩ := J
  have h01 : ¬ half ≤ 0 := fun h => zero_ne_half (le_antisymm unitInterval.nonneg' h)
  obtain rfl | rfl | rfl | rfl | rfl := cases ⟨J, hJ⟩
  · rw [cone_empty]
    exact iff_of_true (mem_carrier_wholeCone x) (empty_subset (index x).1)
  · rw [cone_zero, mem_carrier_ofSegment, Set.uIcc_of_le unitInterval.le_one']
    refine Iff.trans (b := half ≤ (x : unitInterval)) (and_iff_left unitInterval.le_one') ?_
    rw [index]
    split_ifs with h h' h'
    · subst h
      exact iff_of_false h01 (by decide +revert)
    · subst h'
      exact iff_of_true unitInterval.le_one' (by decide +revert)
    · exact iff_of_true h' (by decide +revert)
    · exact iff_of_false h' (by decide +revert)
  · rw [cone_one]
    refine Iff.trans (b := x = (1 : unitInterval)) Iff.rfl ?_
    rw [index]
    split_ifs with h h' h'
    · exact iff_of_false (fun h' => zero_ne_one (h.symm.trans h')) (by decide +revert)
    · exact iff_of_true h' (by decide +revert)
    · exact iff_of_false ‹_› (by decide +revert)
    · exact iff_of_false ‹_› (by decide +revert)
  · rw [cone_zero_one]
    refine Iff.trans (b := x = (1 : unitInterval)) Iff.rfl ?_
    rw [index]
    split_ifs with h h' h'
    · exact iff_of_false (fun h' => zero_ne_one (h.symm.trans h')) (by decide +revert)
    · exact iff_of_true h' (by decide +revert)
    · exact iff_of_false ‹_› (by decide +revert)
    · exact iff_of_false ‹_› (by decide +revert)
  · rw [cone_two]
    refine Iff.trans (b := x = (0 : unitInterval)) Iff.rfl ?_
    rw [index]
    split_ifs with h
    · exact iff_of_true h (by decide +revert)
    all_goals exact iff_of_false h (by decide +revert)

theorem mem_base_or_mem_wall_iff (J : S) (x : I) :
    x ∈ (cone J.1).base ∨ x ∈ wall J.1 ↔ J < index x := by
  obtain ⟨J, hJ⟩ := J
  obtain rfl | rfl | rfl | rfl | rfl := cases ⟨J, hJ⟩
  · rw [cone_empty, wall, ite_eq_left rfl]
    refine Iff.trans (b := (x = (0 : unitInterval) ∨ x = (1 : unitInterval)) ∨
      half ≤ (x : unitInterval)) Iff.rfl ?_
    rw [index]
    split_ifs with h h' h'
    · exact iff_of_true (.inl (.inl h)) (by decide +revert)
    · exact iff_of_true (.inl (.inr h')) (by decide +revert)
    · exact iff_of_true (.inr h') (by decide +revert)
    · exact iff_of_false (by tauto) (by decide +revert)
  · rw [cone_zero, wall, ite_eq_right (by decide +revert), ite_eq_right (by decide +revert)]
    refine Iff.trans (b := x = (1 : unitInterval)) (or_iff_left fun h => h) ?_
    rw [index]
    split_ifs with h h' h'
    · exact iff_of_false (fun h' => zero_ne_one (h.symm.trans h')) (by decide +revert)
    · exact iff_of_true h' (by decide +revert)
    · exact iff_of_false ‹_› (by decide +revert)
    · exact iff_of_false ‹_› (by decide +revert)
  · rw [cone_one, wall, ite_eq_right (by decide +revert), ite_eq_left rfl]
    refine Iff.trans (b := x = (1 : unitInterval)) (or_iff_right fun h => h) ?_
    rw [index]
    split_ifs with h h' h'
    · exact iff_of_false (fun h' => zero_ne_one (h.symm.trans h')) (by decide +revert)
    · exact iff_of_true h' (by decide +revert)
    · exact iff_of_false ‹_› (by decide +revert)
    · exact iff_of_false ‹_› (by decide +revert)
  · rw [cone_zero_one, wall, ite_eq_right (by decide +revert), ite_eq_right (by decide +revert)]
    refine iff_of_false (fun h => h.elim (fun h => h) fun h => h) ?_
    rw [index]
    split_ifs <;> decide +revert
  · rw [cone_two, wall, ite_eq_right (by decide +revert), ite_eq_right (by decide +revert)]
    refine iff_of_false (fun h => h.elim (fun h => h) fun h => h) ?_
    rw [index]
    split_ifs <;> decide +revert

theorem isUnionOfRays_Ici : wholeCone.IsUnionOfRays (Set.Ici half) := fun b t t' h =>
  (half_le_ray_wholeCone_iff b t').2 ((half_le_ray_wholeCone_iff b t).1 h)

/-- **Example** for `ConicCover` with a wall that contains a ray. The sets are `[0, 1]`, `[1/2, 1]`,
`{1}` and `{0}`; the set `{1}` occurs twice. The interval `[0, 1]` is a cone with the vertex `1/2`
and the base `{0, 1}`. Its boundary is `[1/2, 1] ∪ {0}`, the union of the base and the wall
`[1/2, 1]`. So the wall consists of the vertex and one of the two rays. -/
noncomputable def cover : ConicCover S I where
  index := index
  cone J := cone J.1
  mem_carrier_cone_iff := mem_carrier_cone_iff
  wall J := wall J.1
  mem_base_or_mem_wall_iff := mem_base_or_mem_wall_iff
  isUnionOfRays_wall J := by
    obtain ⟨J, hJ⟩ := J
    dsimp only
    obtain rfl | rfl | rfl | rfl | rfl := cases ⟨J, hJ⟩
    · rw [cone_empty, wall, ite_eq_left rfl]
      exact isUnionOfRays_Ici
    · rw [wall, ite_eq_right (by decide +revert), ite_eq_right (by decide +revert)]
      exact fun _ _ _ h => h
    · rw [cone_one]
      exact fun b => b.2.elim
    · rw [cone_zero_one]
      exact fun b => b.2.elim
    · rw [cone_two]
      exact fun b => b.2.elim

/-- The wall of `[0, 1]` is `[1/2, 1]`. -/
theorem coe_wall_empty : (cover.wall ⟨∅, by decide⟩ : Set I) = Set.Ici half := by
  change (wall ∅ : Set I) = _
  rw [wall, ite_eq_left rfl]
  rfl

/-! ### An extension -/

variable (k : Type) [Field k]

/-- The sheaf on `[0, 1]` that is `k` on `[0, 1/2)` and zero on `[1/2, 1]`. -/
noncomputable def leftHalfOpen : ModuleSheaf k I :=
  (restrictDiff k (le_top : (⟨Set.Ici half, isClosed_Ici⟩ : Closeds I) ≤ ⊤)).obj (kI k)

variable {k}

theorem isConic_leftHalfOpen : cover.isConic k (leftHalfOpen k) := fun ⟨J, hJ⟩ => by
  refine isConic_restrictDiff ((cone J).isConic_const _) _ (fun _ _ _ _ => trivial) ?_
  obtain rfl | rfl | rfl | rfl | rfl := cases ⟨J, hJ⟩
  · rw [cone_empty]
    exact isUnionOfRays_Ici
  · rw [cone_zero]
    refine isUnionOfRays_of_subset fun x hx => ?_
    have h := (mem_carrier_ofSegment half_ne_one).1 hx.1
    rw [Set.uIcc_of_le unitInterval.le_one'] at h
    exact h.1
  · rw [cone_one]
    exact fun b => b.2.elim
  · rw [cone_zero_one]
    exact fun b => b.2.elim
  · rw [cone_two]
    exact fun b => b.2.elim

theorem isConic_point : cover.isConic k ((restrictClosed k (pt half)).obj (kI k)) :=
  fun ⟨J, hJ⟩ => by
    refine isConic_restrictClosed ((cone J).isConic_const _) ?_
    obtain rfl | rfl | rfl | rfl | rfl := cases ⟨J, hJ⟩
    · rw [cone_empty]
      exact fun b t _ h => absurd h (wholeCone.ray_mem (b, t)).2
    · rw [cone_zero]
      exact fun b t _ h => absurd h ((ofSegment half 1 half_ne_one).ray_mem (b, t)).2
    · rw [cone_one]
      exact fun b => b.2.elim
    · rw [cone_zero_one]
      exact fun b => b.2.elim
    · rw [cone_two]
      exact fun b => b.2.elim

/-- The sheaf `leftHalfOpen k` has a model that is `k` at `{2}` and zero at the other sets. -/
theorem exists_model_leftHalfOpen : ∃ M : cover.SheafModel (leftHalfOpen k),
    M.diagram = pointDiagram k ⟨{2}, by decide⟩ := by
  let M := SheafModel.ofIsConic (isConic_leftHalfOpen (k := k))
  have h0 (x : unitInterval) (hx : half ≤ x) :
      IsZero ((stalk k (X := I) x).obj (leftHalfOpen k)) :=
    supportedOn_restrictDiff _ (kI k) _ fun h => h.2 hx
  have h (J : S) (hJ : J ≠ ⟨{2}, by decide⟩) : IsZero (M.diagram.obj J) := by
    refine IsZero.of_iso ?_ (M.stalkIso J)
    change IsZero ((stalk k (cone J.1).vertex).obj _)
    obtain h | h | h | h | h := cases J
    · rw [h, cone_empty]
      exact h0 half le_rfl
    · rw [h, cone_zero]
      exact h0 half le_rfl
    · rw [h, cone_one]
      exact h0 1 unitInterval.le_one'
    · rw [h, cone_zero_one]
      exact h0 1 unitInterval.le_one'
    · exact (hJ (Subtype.ext h)).elim
  obtain ⟨e₁⟩ : Nonempty ((stalk k (cone {2}).vertex).obj (leftHalfOpen k) ≅ .of k k) := by
    rw [cone_two]
    obtain ⟨e⟩ := nonempty_stalk_restrictDiff_iso (X := I)
      (le_top : (⟨Set.Ici half, isClosed_Ici⟩ : Closeds I) ≤ ⊤) (kI k) (x := (0 : unitInterval))
      trivial fun h => zero_ne_half (le_antisymm unitInterval.nonneg' h)
    exact ⟨e ≪≫ (constStalkIso k (X := I) (0 : unitInterval)).app (.of k k)⟩
  obtain ⟨e⟩ := nonempty_iso_pointDiagram h (M.stalkIso ⟨{2}, by decide⟩ ≪≫ e₁)
  exact ⟨M.ofIso e.symm, rfl⟩

variable (M : cover.SheafModel ((restrictClosed k (pt half)).obj (kI k)))

/-- Every model of the sheaf that is `k` at the point `1/2` is zero at `{2}`. -/
theorem isZero_model_point : IsZero (M.diagram.obj ⟨{2}, by decide⟩) := by
  refine IsZero.of_iso ?_ (M.stalkIso ⟨{2}, by decide⟩)
  change IsZero ((stalk k (cone {2}).vertex).obj _)
  rw [cone_two]
  exact supportedOn_restrictClosed (k := k) (pt half) (kI k) (0 : unitInterval) zero_ne_half

/-- Every model of the sheaf that is `k` at the point `1/2` has the value `k` at `∅`. -/
theorem nonempty_model_point_iso : Nonempty (M.diagram.obj ⟨∅, by decide⟩ ≅ .of k k) := by
  have h := isIso_stalk_toRestrictClosed (k := k) (pt half) (kI k) (x := half) rfl
  obtain ⟨e⟩ : Nonempty ((stalk k (cone ∅).vertex).obj
      ((restrictClosed k (pt half)).obj (kI k)) ≅ .of k k) := by
    rw [cone_empty]
    exact ⟨(@asIso _ _ _ _ _ h).symm ≪≫ (constStalkIso k (X := I) half).app (.of k k)⟩
  exact ⟨M.stalkIso ⟨∅, by decide⟩ ≪≫ e⟩

private theorem isZero_of_le (J : S) (h : J ≤ ⟨{2}, by decide⟩) (hJ : J ≠ ⟨∅, by decide⟩) :
    IsZero (M.diagram.obj J) := by
  obtain rfl : J = ⟨{2}, by decide⟩ := by decide +revert
  exact isZero_model_point M

/-- **Example** for `ConicCover.extEquiv` with a wall that contains a ray. The extensions of the
sheaf that is `k` at the point `1/2` by the sheaf that is `k` on `[0, 1/2)` are a vector space of
dimension `1`. -/
theorem nonempty_ext_equiv :
    Nonempty (Ext.{0} ((restrictClosed k (pt half)).obj (kI k)) (leftHalfOpen k) 1 ≃ₗ[k] k) := by
  have := HasExt.standard (S ⥤ ModuleCat.{0} k)
  let M := SheafModel.ofIsConic (isConic_point (k := k))
  obtain ⟨M', hM'⟩ := exists_model_leftHalfOpen (k := k)
  obtain ⟨e₀⟩ := nonempty_model_point_iso M
  have e := extEquiv isConic_point isConic_leftHalfOpen M M' 1
  rw [hM'] at e
  exact ⟨e ≪≫ₗ extPointDiagramEquivOfIsZero (isZero_of_le M) (empty_subset _) (by decide) ≪≫ₗ
    e₀.toLinearEquiv.congrLeft k k ≪≫ₗ LinearMap.ringLmapEquivSelf k k k⟩

/-- In the other degrees there are no extensions. -/
theorem ext_eq_zero {n : ℕ} (hn : n ≠ 1)
    (a : Ext.{0} ((restrictClosed k (pt half)).obj (kI k)) (leftHalfOpen k) n) : a = 0 := by
  have := HasExt.standard (S ⥤ ModuleCat.{0} k)
  let M := SheafModel.ofIsConic (isConic_point (k := k))
  obtain ⟨M', hM'⟩ := exists_model_leftHalfOpen (k := k)
  have e := extEquiv isConic_point isConic_leftHalfOpen M M' n
  rw [hM'] at e
  have := subsingleton_ext_pointDiagram_of_isZero (n := n) (isZero_of_le M) fun h => hn (by
    have h1 : dim ({2} : Finset (Fin 3)) = 0 := by decide
    have h2 : dim (∅ : Finset (Fin 3)) = -1 := by decide
    lia)
  exact e.injective.subsingleton.elim _ _

end ConicCover.RayWall
