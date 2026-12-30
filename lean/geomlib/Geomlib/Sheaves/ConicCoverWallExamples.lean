/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCoverExamples

/-!
# An example with a wall, and why a wall has to be a union of rays

We look at the interval `[0, 1]` as a cone with the vertex `0` and the base `{1}`, together with the
two points `q` and `1`. The index set consists of `∅`, `{0}`, `{1}`, and the sets are
`A_∅ = [0, 1]`, `A_{0} = {q}`, `A_{1} = {1}`. So `∂A_∅ = {q, 1}`; the point `1` is the base, and the
wall must be `{q}`.

For `q = 0` the wall is the vertex, and we have a conic covering. For `0 < q < 1` all conditions
are satisfied except that the wall is a union of rays, and the comparison with diagrams is wrong.

## Main definitions

* `ConicCover.Wall.cover`: the covering for `q = 0`.
* `ConicCover.Wall.halfOpen`: the sheaf on `[0, 1]` that is `k` on `(0, 1]` and zero at `0`.

## Main results

* `ConicCover.Wall.nonempty_ext_halfOpen_equiv`, `ConicCover.Wall.ext_halfOpen_eq_zero`: the groups
  `Ext F F n` for this sheaf, from the covering with the wall.
* `ConicCover.Wall.finrank_end_eq_one_and_two`: the counterexample for `0 < q < 1`.
-/

open CategoryTheory Limits TopologicalSpace Topology Abelian Finset

namespace ConicCover.Wall

open ModuleSheaf ModuleSheaf.Interval TopologicalCone FaceDiagram

/-! ### The sets -/

/-- The index set: the subsets `∅`, `{0}` and `{1}` of `{0, 1}`. -/
def S : Set (Finset (Fin 2)) := {J | J ≠ univ}

instance : DecidablePred (· ∈ S) := fun J => inferInstanceAs (Decidable (J ≠ univ))

instance : S.OrdConnected :=
  ⟨fun _ _ _ hL _ hJ h => hL (univ_subset_iff.1 (h ▸ hJ.2))⟩

/-- The element `∅` of the index set. -/
def whole : S := ⟨∅, by decide⟩

/-- The elements `{0}` and `{1}` of the index set. -/
def single (i : Fin 2) : S := ⟨{i}, by decide +revert⟩

theorem cases (J : S) : J = whole ∨ J = single 0 ∨ J = single 1 := by
  revert J
  decide

/-- The sets `[0, 1]`, `{q}` and `{1}` as cones. The vertex of `[0, 1]` is `0`, its base is
`{1}`. -/
noncomputable def cone (q : unitInterval) (J : S) : TopologicalCone I :=
  if J = single 0 then point (X := I) q isClosed_singleton else
    if J = single 1 then point (X := I) 1 isClosed_singleton else ofSegment 0 1 zero_ne_one

open Classical in
/-- The greatest `J` such that `x ∈ A_J`. -/
noncomputable def index (q : unitInterval) (x : I) : S :=
  if x = q then single 0 else if x = 1 then single 1 else whole

/-- The wall of `[0, 1]` is `{q}`, the walls of the two points are empty. -/
def wall (q : unitInterval) (J : S) : Closeds I := if J = whole then pt q else ⊥

theorem cone_single_zero (q : unitInterval) :
    cone q (single 0) = point (X := I) q isClosed_singleton := ite_eq_left rfl

theorem cone_single_one (q : unitInterval) :
    cone q (single 1) = point (X := I) 1 isClosed_singleton :=
  (ite_eq_right (by decide)).trans (ite_eq_left rfl)

theorem base_cone_single (q : unitInterval) (i : Fin 2) : (cone q (single i)).base = ∅ := by
  fin_cases i
  exacts [congrArg TopologicalCone.base (cone_single_zero q),
    congrArg TopologicalCone.base (cone_single_one q)]

theorem cone_whole (q : unitInterval) : cone q whole = ofSegment 0 1 zero_ne_one :=
  (ite_eq_right (by decide)).trans (ite_eq_right (by decide))

theorem mem_carrier_cone_whole (q : unitInterval) (x : I) : x ∈ (cone q whole).carrier := by
  rw [cone_whole]
  refine (mem_carrier_ofSegment zero_ne_one).2 ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact ⟨x.2.1, x.2.2⟩

variable {q : unitInterval}

/-- For every `q ≠ 1` the sets are given by the function `index q`. -/
theorem mem_carrier_cone_iff (hq : q ≠ 1) (J : S) (x : I) :
    x ∈ (cone q J).carrier ↔ J ≤ index q x := by
  obtain rfl | rfl | rfl := cases J
  · exact iff_of_true (mem_carrier_cone_whole q x) (empty_subset (index q x).1)
  · rw [cone_single_zero]
    refine Iff.trans (b := x = q) Iff.rfl ?_
    rw [index]
    split_ifs with h h' <;> simp only [h] <;> decide
  · rw [cone_single_one]
    refine Iff.trans (b := x = 1) Iff.rfl ?_
    rw [index]
    split_ifs with h h'
    · exact iff_of_false (fun h' => hq (h.symm.trans h')) (by decide)
    · exact iff_of_true h' le_rfl
    · exact iff_of_false h' (by decide)

/-- For every `q` the set `∂A_J` is the union of the base and of `wall q J`. -/
theorem mem_base_or_mem_wall_iff (q : unitInterval) (J : S) (x : I) :
    x ∈ (cone q J).base ∨ x ∈ wall q J ↔ J < index q x := by
  obtain rfl | rfl | rfl := cases J
  · rw [cone_whole, wall, ite_eq_left rfl]
    refine Iff.trans (b := x = 1 ∨ x = q) Iff.rfl ?_
    rw [index]
    split_ifs with h h'
    · exact iff_of_true (.inr h) (by decide)
    · exact iff_of_true (.inl h') (by decide)
    · exact iff_of_false (not_or.2 ⟨h', h⟩) (by decide)
  · rw [cone_single_zero, wall, ite_eq_right (by decide)]
    refine iff_of_false (fun h => h.elim (fun h => h) fun h => h) ?_
    rw [index]
    split_ifs <;> decide
  · rw [cone_single_one, wall, ite_eq_right (by decide)]
    refine iff_of_false (fun h => h.elim (fun h => h) fun h => h) ?_
    rw [index]
    split_ifs <;> decide

/-- **Example** for `ConicCover` with a wall that is not empty. The sets are `[0, 1]`, `{0}` and
`{1}`. The interval is a cone with the vertex `0` and the base `{1}`, and its boundary `{0, 1}` is
the union of the base and the wall `{0}`. So the wall consists of the vertex. -/
noncomputable def cover : ConicCover S I where
  index := index 0
  cone := cone 0
  mem_carrier_cone_iff := mem_carrier_cone_iff zero_ne_one
  wall := wall 0
  mem_base_or_mem_wall_iff := mem_base_or_mem_wall_iff 0
  isUnionOfRays_wall J b t _ h := by
    refine absurd h fun h => ?_
    by_cases hJ : J = whole
    · subst hJ
      rw [wall, ite_eq_left rfl] at h
      refine ((cone 0 whole).ray_mem (b, t)).2 (h.trans ?_)
      rw [cone_whole]
      rfl
    · rw [wall, ite_eq_right hJ] at h
      exact h

/-- The vertex of `[0, 1]` lies in the wall. -/
theorem vertex_mem_wall : (cover.cone whole).vertex ∈ cover.wall whole := by
  change (cone 0 whole).vertex ∈ wall 0 whole
  rw [cone_whole, wall, ite_eq_left rfl]
  rfl

/-! ### A sheaf -/

variable (k : Type) [Field k]

/-- The sheaf on `[0, 1]` that is `k` on `(0, 1]` and zero at the point `0`. -/
noncomputable def halfOpen : ModuleSheaf k I :=
  (restrictDiff k (le_top : pt 0 ≤ ⊤)).obj (kI k)

theorem nonempty_stalk_halfOpen_iso {t : unitInterval} (h : t ≠ 0) :
    Nonempty ((stalk k (X := I) t).obj (halfOpen k) ≅ .of k k) := by
  obtain ⟨e⟩ := nonempty_stalk_restrictDiff_iso (X := I) (le_top : pt 0 ≤ ⊤) (kI k) (x := t)
    trivial h
  exact ⟨e ≪≫ (constStalkIso k (X := I) t).app (.of k k)⟩

theorem isZero_stalk_halfOpen : IsZero ((stalk k (X := I) 0).obj (halfOpen k)) :=
  supportedOn_restrictDiff (le_top : pt 0 ≤ ⊤) (kI k) _ fun h => h.2 rfl

variable {k}

/-- For every `q` the sheaf is conic for the three cones. -/
theorem isConic_halfOpen (q : unitInterval) (J : S) : (cone q J).isConic k (halfOpen k) := by
  refine isConic_restrictDiff ((cone q J).isConic_const _) _ (fun _ _ _ _ => trivial)
    fun b t _ h => ?_
  obtain rfl | rfl | rfl := cases J
  · refine absurd h fun h => ((cone q whole).ray_mem (b, t)).2 (h.trans ?_)
    rw [cone_whole]
    rfl
  exacts [((base_cone_single q 0).le b.2).elim, ((base_cone_single q 1).le b.2).elim]

theorem isConic_cover_halfOpen : cover.isConic k (halfOpen k) := isConic_halfOpen 0

/-- The sheaf has a model that is `k` at `{1}` and zero at `∅` and `{0}`. -/
theorem exists_model_halfOpen : ∃ M : cover.SheafModel (halfOpen k),
    M.diagram = pointDiagram k (single 1) := by
  let M := SheafModel.ofIsConic (isConic_cover_halfOpen (k := k))
  have h (J : S) (hJ : J ≠ single 1) : IsZero (M.diagram.obj J) := by
    refine IsZero.of_iso ?_ (M.stalkIso J)
    change IsZero ((stalk k (cone 0 J).vertex).obj _)
    obtain rfl | rfl | rfl := cases J
    · rw [cone_whole]
      exact isZero_stalk_halfOpen k
    · rw [cone_single_zero]
      exact isZero_stalk_halfOpen k
    · exact (hJ rfl).elim
  obtain ⟨e₁⟩ : Nonempty ((stalk k (cone 0 (single 1)).vertex).obj (halfOpen k) ≅ .of k k) := by
    rw [cone_single_one]
    exact nonempty_stalk_halfOpen_iso k one_ne_zero
  obtain ⟨e⟩ := nonempty_iso_pointDiagram h (M.stalkIso (single 1) ≪≫ e₁)
  exact ⟨M.ofIso e.symm, rfl⟩

/-- **Example** for `ConicCover.extEquiv` with a wall. The sheaf that is `k` on `(0, 1]` and zero
at `0` has the endomorphism ring `k`. -/
theorem nonempty_ext_halfOpen_equiv : Nonempty (Ext.{0} (halfOpen k) (halfOpen k) 0 ≃ₗ[k] k) := by
  have := HasExt.standard (S ⥤ ModuleCat.{0} k)
  obtain ⟨M, hM⟩ := exists_model_halfOpen (k := k)
  have e := extEquiv isConic_cover_halfOpen isConic_cover_halfOpen M M 0
  rw [hM] at e
  exact ⟨e ≪≫ₗ extPointDiagramEquiv le_rfl (by simp)⟩

theorem ext_halfOpen_eq_zero {n : ℕ} (hn : n ≠ 0) (a : Ext.{0} (halfOpen k) (halfOpen k) n) :
    a = 0 := by
  have := HasExt.standard (S ⥤ ModuleCat.{0} k)
  obtain ⟨M, hM⟩ := exists_model_halfOpen (k := k)
  have h : Subsingleton (Ext M.diagram M.diagram n) := by
    rw [hM]
    exact subsingleton_ext_pointDiagram fun h => hn (by have := h.2; omega)
  exact (extEquiv isConic_cover_halfOpen isConic_cover_halfOpen M M n).injective
    (Subsingleton.elim _ _)

/-! ### The counterexample -/

/-- Let `M` be a diagram that is zero at `∅`. Then the endomorphisms at `{0}` and at `{1}` are
independent of each other. -/
theorem finrank_end_of_isZero {M : S ⥤ ModuleCat.{0} k} (h : IsZero (M.obj whole))
    (e : ∀ i, Nonempty (M.obj (single i) ≅ .of k k)) : Module.finrank k (M ⟶ M) = 2 := by
  let Φ : (M ⟶ M) →ₗ[k] (M.obj (single 0) ⟶ M.obj (single 0)) ×
      (M.obj (single 1) ⟶ M.obj (single 1)) :=
    { toFun α := (α.app _, α.app _)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h1 (i : Fin 2) : Module.finrank k (M.obj (single i) ⟶ M.obj (single i)) = 1 := by
    obtain ⟨e⟩ := e i
    rw [(Linear.homCongr k e e ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
      LinearMap.ringLmapEquivSelf k k k).finrank_eq, Module.finrank_self]
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun α β hαβ => ?_, fun f => ?_⟩
    · ext1
      ext1 J
      obtain rfl | rfl | rfl := cases J
      exacts [h.eq_of_src _ _, congrArg Prod.fst hαβ, congrArg Prod.snd hαβ]
    · let g : ∀ J, M.obj J ⟶ M.obj J :=
        Function.update (Function.update 0 (single 0) f.1) (single 1) f.2
      have h₀ : g (single 0) = f.1 :=
        (Function.update_of_ne (by decide) _ _).trans (Function.update_self ..)
      have h₁ : g (single 1) = f.2 := Function.update_self ..
      refine ⟨{ app := g, naturality := fun I J a => ?_ }, Prod.ext h₀ h₁⟩
      obtain rfl | hI := cases I
      · exact h.eq_of_src _ _
      · obtain rfl : I = J := by
          have ha := leOfHom a
          clear * - hI ha
          revert I J
          decide
        obtain rfl : a = 𝟙 _ := Subsingleton.elim _ _
        simp
  have h2 (i : Fin 2) : Module.Finite k (M.obj (single i) ⟶ M.obj (single i)) :=
    Module.finite_of_finrank_eq_succ (h1 i)
  rw [(LinearEquiv.ofBijective Φ hΦ).finrank_eq, Module.finrank_prod, h1, h1]

/-- **A counterexample.** Let `0 < q < 1`. The sets `[0, 1]`, `{q}`, `{1}` with the wall `{q}`
satisfy the conditions of `ConicCover` except that the wall is a union of rays, see
`ConicCover.Wall.mem_carrier_cone_iff` and `ConicCover.Wall.mem_base_or_mem_wall_iff`. Let `F` be
the sheaf that is `k` on `(0, 1]` and zero at `0`. It is conic for the three cones, and `End F` has
the dimension `1`; but for every diagram `M` whose values are the stalks of `F` at the vertices
`0`, `q`, `1`, the algebra `End M` has the dimension `2`. So `ConicCover.extEquiv` is wrong without
the condition on the wall. (The statement is true for `q = 1`, too. But then two of the sets are
equal, and it is not a counterexample.) -/
theorem finrank_end_eq_one_and_two (hq : q ≠ 0) :
    (∀ J, (cone q J).isConic k (halfOpen k)) ∧
      Module.finrank k (halfOpen k ⟶ halfOpen k) = 1 ∧
      ∀ M : S ⥤ ModuleCat.{0} k,
        (∀ J, Nonempty (M.obj J ≅ (stalk k (cone q J).vertex).obj (halfOpen k))) →
          Module.finrank k (M ⟶ M) = 2 := by
  refine ⟨isConic_halfOpen q, ?_, fun M hM => finrank_end_of_isZero ?_ fun i => ?_⟩
  · obtain ⟨e⟩ := nonempty_ext_halfOpen_equiv (k := k)
    rw [(Ext.linearEquiv₀.symm ≪≫ₗ e).finrank_eq, Module.finrank_self]
  · obtain ⟨e⟩ := hM whole
    rw [cone_whole] at e
    exact (isZero_stalk_halfOpen k).of_iso e
  · obtain ⟨e⟩ := hM (single i)
    fin_cases i
    · erw [cone_single_zero] at e
      obtain ⟨e'⟩ := nonempty_stalk_halfOpen_iso k hq
      exact ⟨e ≪≫ e'⟩
    · erw [cone_single_one] at e
      obtain ⟨e'⟩ := nonempty_stalk_halfOpen_iso k one_ne_zero
      exact ⟨e ≪≫ e'⟩

end ConicCover.Wall
