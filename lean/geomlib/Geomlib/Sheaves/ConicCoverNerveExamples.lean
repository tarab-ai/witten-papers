/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCoverWallExamples
import Geomlib.Sheaves.ConicLocalModel

/-!
# An example of a nerve with walls that are not empty

We cover the interval `[0, 1]` by the three sets `A_0 = [0, 1]`, `A_1 = {0}` and `A_2 = {1}`. The
faces of the nerve are `{0}`, `{1}`, `{2}`, `{0, 1}`, `{0, 2}`. The interval is a cone with the
vertex `0` and the base `{1}`. The points of `A_0` that lie in a further set are `0` and `1`, so the
wall of `A_0` is `{0}`. The set `A_1` lies in `A_0`, so its wall is the whole set `{0}`, and in the
same way the wall of `A_2` is `{1}`. The walls of the two edges are empty.

The vertex `0` of the nerve can be added to every face. For every such simplicial complex the
cohomology with constant coefficients is `k` in degree `0` and zero in the other degrees. This gives
the cohomology of `[0, 1]`.

## Main definitions

* `ConicCover.WallNerve.cover`: the conic covering.
* `ConicCover.WallNerve.shiftedEndEquiv`: the algebra of the shifted endomorphisms of the constant
  sheaf on `[0, 1]`, from the local model of the constant sheaf.

## Main results

* `FaceDiagram.exactAt_constDiagram_of_insert_mem`,
  `FaceDiagram.nonempty_homology_constDiagram_zero_equiv`: the cohomology of a simplicial complex
  with a vertex that can be added to every face.
* `ConicCover.WallNerve.coe_wall_apex`, `ConicCover.WallNerve.coe_wall_zeroFace`,
  `ConicCover.WallNerve.coe_wall_oneFace`: the walls that are not empty.
* `ConicCover.WallNerve.nonempty_ext_kI_zero_equiv`, `ConicCover.WallNerve.ext_kI_eq_zero`: the
  cohomology of `[0, 1]` with constant coefficients.
-/

open CategoryTheory TopologicalSpace Abelian Finset

universe w₁ w₂ w₃ w₄ u

/-! ### Simplicial complexes with a vertex that can be added to every face -/

namespace FaceDiagram

variable {ι : Type u} [LinearOrder ι] {R : Type u} [CommRing R] {K : PreAbstractSimplicialComplex ι}
  {v : ι}

/-- If the vertex `v` can be added to every face of a simplicial complex, then the cohomology with
constant coefficients is zero in all degrees except `0`. -/
theorem exactAt_constDiagram_of_insert_mem (h : ∀ I ∈ K.faces, insert v I ∈ K.faces) {n : ℤ}
    (hn : n ≠ 0) : (cechFunctor.obj (constDiagram R K)).ExactAt n := by
  refine exactAt_cechFunctor_iff.2 fun z hz h0 => ?_
  let ρ (I : K.faces) (hI : insert v I.1 ∈ K.faces) :
      (constDiagram R K).obj ⟨insert v I.1, hI⟩ →ₗ[R] (constDiagram R K).obj I := LinearMap.id
  refine ⟨insertVertex ρ z, hasDegree_insertVertex n z hz, funext fun I => ?_⟩
  have h1 := cobd_insertVertex_add (ρ := ρ) (fun _ _ _ _ _ _ => rfl) z I (h I I.2) fun i _ hi' => ?_
  · rw [h0, map_zero, add_zero] at h1
    exact h1
  · have h4 : I.1.erase i = ∅ := by
      by_contra h
      exact hi' ((K.isRelLowerSet_faces I.2).2 (erase_subset i I.1) (ne_empty_iff_nonempty.1 h))
    have hS : {v} ∈ K.faces := (K.isRelLowerSet_faces (h I I.2)).2
      (singleton_subset_iff.2 (mem_insert_self v I.1)) (singleton_nonempty v)
    rw [h4, insert_empty_eq, res_apply (I := ⟨{v}, hS⟩) (singleton_subset_iff.2
      (mem_insert_self v I.1)), mem_cochains_iff.1 hz ⟨{v}, hS⟩ (by simpa [dim] using hn.symm),
      map_zero, map_zero]

variable (R) in
/-- If the vertex `v` can be added to every face of a simplicial complex, then the cohomology with
constant coefficients in degree `0` is the ring of the coefficients. -/
theorem nonempty_homology_constDiagram_zero_equiv (hv : {v} ∈ K.faces)
    (h : ∀ I ∈ K.faces, insert v I ∈ K.faces) :
    Nonempty ((cechFunctor.obj (constDiagram R K)).homology 0 ≃ₗ[R] R) := by
  let f : ModuleCat.sectionsSubmodule (constDiagram R K) →ₗ[R] R :=
    { toFun s := s.1 ⟨{v}, hv⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  refine ⟨sectionsEquivHomology.symm ≪≫ₗ LinearEquiv.ofBijective f ⟨?_, fun a =>
    ⟨⟨fun _ => a, fun _ => rfl⟩, rfl⟩⟩⟩
  refine fun s t (hst : s.1 ⟨{v}, hv⟩ = t.1 ⟨{v}, hv⟩) => Subtype.ext (funext fun I => ?_)
  have key (s : ModuleCat.sectionsSubmodule (constDiagram R K)) : s.1 I = s.1 ⟨{v}, hv⟩ := by
    let J : K.faces := ⟨insert v I.1, h I I.2⟩
    have h1 : s.1 I = s.1 J := s.2 (homOfLE (show I ≤ J from subset_insert v I.1))
    have h2 : s.1 ⟨{v}, hv⟩ = s.1 J := s.2 (homOfLE (show (⟨{v}, hv⟩ : K.faces) ≤ J from
      singleton_subset_iff.2 (mem_insert_self v I.1)))
    exact h1.trans h2.symm
  exact (key s).trans (hst.trans (key t).symm)

end FaceDiagram

namespace ConicCover.WallNerve

open ModuleSheaf ModuleSheaf.Interval TopologicalCone FaceDiagram FaceDiagram.LocalFamily

/-! ### The sets and the nerve -/

/-- The sets `[0, 1]`, `{0}` and `{1}`. -/
def segmentSet : Fin 3 → Set I :=
  ![Set.univ, {x | x = (0 : unitInterval)}, {x | x = (1 : unitInterval)}]

theorem mem_segmentSet_zero (x : I) : x ∈ segmentSet 0 := Set.mem_univ x

theorem mem_segmentSet_one {x : I} : x ∈ segmentSet 1 ↔ x = (0 : unitInterval) := Iff.rfl

theorem mem_segmentSet_two {x : I} : x ∈ segmentSet 2 ↔ x = (1 : unitInterval) := Iff.rfl

/-- The five faces of the nerve. -/
theorem faces_cases (J : (nerve segmentSet).faces) :
    J.1 = {0} ∨ J.1 = {1} ∨ J.1 = {2} ∨ J.1 = {0, 1} ∨ J.1 = {0, 2} := by
  have h : ¬ (1 ∈ J.1 ∧ 2 ∈ J.1) := fun ⟨h1, h2⟩ => by
    obtain ⟨-, x, hx⟩ := J.2
    exact zero_ne_one (α := unitInterval)
      ((mem_segmentSet_one.1 (hx 1 h1)).symm.trans (mem_segmentSet_two.1 (hx 2 h2)))
  have key : ∀ J : Finset (Fin 3), J.Nonempty → ¬ (1 ∈ J ∧ 2 ∈ J) →
    J = {0} ∨ J = {1} ∨ J = {2} ∨ J = {0, 1} ∨ J = {0, 2} := by decide
  exact key J.1 J.2.1 h

/-- The vertex `0` of the nerve can be added to every face. -/
theorem insert_zero_mem_faces (J : Finset (Fin 3)) (hJ : J ∈ (nerve segmentSet).faces) :
    insert 0 J ∈ (nerve segmentSet).faces :=
  ⟨insert_nonempty 0 J, hJ.2.imp fun x hx => (forall_mem_insert _ _ _).2
    ⟨mem_segmentSet_zero x, hx⟩⟩

/-- The face `{0}` of the nerve, for the set `[0, 1]`. -/
def apex : (nerve segmentSet).faces :=
  ⟨{0}, singleton_nonempty 0, (0 : unitInterval), fun a ha => by
    rw [mem_singleton.1 ha]
    exact mem_segmentSet_zero _⟩

/-- The face `{1}` of the nerve, for the set `{0}`. -/
def zeroFace : (nerve segmentSet).faces :=
  ⟨{1}, singleton_nonempty 1, (0 : unitInterval), fun a ha => by
    rw [mem_singleton.1 ha]
    exact mem_segmentSet_one.2 rfl⟩

/-- The face `{2}` of the nerve, for the set `{1}`. -/
def oneFace : (nerve segmentSet).faces :=
  ⟨{2}, singleton_nonempty 2, (1 : unitInterval), fun a ha => by
    rw [mem_singleton.1 ha]
    exact mem_segmentSet_two.2 rfl⟩

/-! ### The cones and the walls -/

/-- The intersections of the sets as cones. The vertex of `[0, 1]` is `0`, its base is `{1}`. -/
noncomputable def cone (J : Finset (Fin 3)) : TopologicalCone I :=
  if 1 ∈ J then point (X := I) (0 : unitInterval) isClosed_singleton else
    if 2 ∈ J then point (X := I) (1 : unitInterval) isClosed_singleton else
      ofSegment 0 1 zero_ne_one

/-- The walls of `[0, 1]` and of `{0}` are `{0}`, the wall of `{1}` is `{1}`. The walls of the two
edges of the nerve are empty. -/
def wall (J : Finset (Fin 3)) : Closeds I :=
  if J = {0} ∨ J = {1} then pt (0 : unitInterval) else
    if J = {2} then pt (1 : unitInterval) else ⊥

theorem mem_carrier_segment (x : I) : x ∈ (ofSegment 0 1 zero_ne_one).carrier := by
  refine (mem_carrier_ofSegment zero_ne_one).2 ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact ⟨x.2.1, x.2.2⟩

theorem mem_carrier_cone (J : (nerve segmentSet).faces) (x : I) :
    x ∈ (cone J.1).carrier ↔ ∀ a ∈ J.1, x ∈ segmentSet a := by
  obtain h | h | h | h | h := faces_cases J <;> rw [h]
  · refine iff_of_true (mem_carrier_segment x) fun a ha => ?_
    rw [mem_singleton.1 ha]
    exact mem_segmentSet_zero x
  · simp only [mem_singleton, forall_eq]
    exact Iff.rfl
  · simp only [mem_singleton, forall_eq]
    exact Iff.rfl
  · simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact (and_iff_right (mem_segmentSet_zero x)).symm
  · simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact (and_iff_right (mem_segmentSet_zero x)).symm

theorem mem_base_or_mem_wall (J : (nerve segmentSet).faces) (x : I) :
    x ∈ (cone J.1).base ∨ x ∈ wall J.1 ↔
      (∀ a ∈ J.1, x ∈ segmentSet a) ∧ ∃ a ∉ J.1, x ∈ segmentSet a := by
  have h1 : ¬ (x = (0 : unitInterval) ∧ x = (1 : unitInterval)) := fun h =>
    zero_ne_one (α := unitInterval) (h.1.symm.trans h.2)
  have h2 (p : Fin 3 → Prop) (h : ∃ a, p a) : p 0 ∨ p 1 ∨ p 2 := by
    obtain ⟨a, ha⟩ := h
    fin_cases a
    exacts [.inl ha, .inr (.inl ha), .inr (.inr ha)]
  obtain h | h | h | h | h := faces_cases J <;> rw [h]
  · simp only [mem_singleton, forall_eq]
    refine ⟨fun h3 => ⟨mem_segmentSet_zero x, ?_⟩, fun ⟨_, h3⟩ => ?_⟩
    · exact h3.elim (fun h3 => ⟨2, by decide, h3⟩) fun h3 => ⟨1, by decide, h3⟩
    · obtain ⟨h4, -⟩ | h4 | h4 := h2 _ h3
      exacts [absurd rfl h4, .inr h4.2, .inl h4.2]
  · simp only [mem_singleton, forall_eq]
    exact ⟨fun h3 => ⟨h3.elim (fun h3 => h3.elim) id, 0, by decide, mem_segmentSet_zero x⟩,
      fun h3 => .inr h3.1⟩
  · simp only [mem_singleton, forall_eq]
    exact ⟨fun h3 => ⟨h3.elim (fun h3 => h3.elim) id, 0, by decide, mem_segmentSet_zero x⟩,
      fun h3 => .inr h3.1⟩
  · simp only [forall_mem_insert, mem_singleton, forall_eq]
    refine iff_of_false (fun h3 => h3.elim id id) fun ⟨⟨_, h3⟩, h4⟩ => ?_
    obtain ⟨h5, -⟩ | ⟨h5, -⟩ | ⟨-, h5⟩ := h2 _ h4
    exacts [h5 (by decide), h5 (by decide), h1 ⟨h3, h5⟩]
  · simp only [forall_mem_insert, mem_singleton, forall_eq]
    refine iff_of_false (fun h3 => h3.elim id id) fun ⟨⟨_, h3⟩, h4⟩ => ?_
    obtain ⟨h5, -⟩ | ⟨-, h5⟩ | ⟨h5, -⟩ := h2 _ h4
    exacts [h5 (by decide), h1 ⟨h5, h3⟩, h5 (by decide)]

theorem isUnionOfRays_wall (J : Finset (Fin 3)) : (cone J).IsUnionOfRays (wall J) := by
  intro b t t' h
  by_cases h1 : 1 ∈ J
  · have h0 : (cone J).base = ∅ := congrArg TopologicalCone.base (ite_eq_left h1)
    exact absurd b.2 (Set.eq_empty_iff_forall_notMem.1 h0 b.1)
  by_cases h2 : 2 ∈ J
  · have h0 : (cone J).base = ∅ :=
      congrArg TopologicalCone.base ((ite_eq_right h1).trans (ite_eq_left h2))
    exact absurd b.2 (Set.eq_empty_iff_forall_notMem.1 h0 b.1)
  refine absurd h fun h => ?_
  by_cases h0 : J = {0}
  · subst h0
    exact ((cone {0}).ray_mem (b, t)).2 h
  · have h3 : J ≠ {1} := fun h3 => h1 (h3 ▸ mem_singleton_self 1)
    have h4 : J ≠ {2} := fun h4 => h2 (h4 ▸ mem_singleton_self 2)
    rw [wall, ite_eq_right (not_or.2 ⟨h0, h3⟩), ite_eq_right h4] at h
    exact h

/-- **Example** for `ConicCover.ofFamily` with walls that are not empty. The covering of `[0, 1]` by
the sets `[0, 1]`, `{0}` and `{1}`. -/
noncomputable def cover : ConicCover (nerve segmentSet).faces I :=
  ofFamily segmentSet (fun x => ⟨0, mem_segmentSet_zero x⟩) (fun J => cone J.1) mem_carrier_cone
    (fun J => wall J.1) mem_base_or_mem_wall fun J => isUnionOfRays_wall J.1

/-- The wall of `[0, 1]` is the point `0`. The other point that lies in two sets of the covering is
the base. -/
theorem coe_wall_apex : (cover.wall apex : Set I) = {(0 : unitInterval)} := rfl

/-- The wall of the set `{0}` is the whole set, since `{0}` is contained in `[0, 1]`. -/
theorem coe_wall_zeroFace : (cover.wall zeroFace : Set I) = {(0 : unitInterval)} := rfl

/-- The wall of the set `{1}` is the whole set, since `{1}` is contained in `[0, 1]`. -/
theorem coe_wall_oneFace : (cover.wall oneFace : Set I) = {(1 : unitInterval)} := rfl

/-! ### The cohomology with constant coefficients -/

variable (k : Type) [Field k]

/-- **Example** for `ConicCover.nerveHomologyEquiv` with walls that are not empty:
`H⁰([0, 1]; k) = k`. -/
theorem nonempty_ext_kI_zero_equiv : Nonempty (Ext.{0} (kI k) (kI k) 0 ≃ₗ[k] k) := by
  have : Injective (ModuleCat.of k k) := injective_of_isSemisimpleRing _
  obtain ⟨e⟩ := nonempty_homology_constDiagram_zero_equiv k apex.2 insert_zero_mem_faces
  exact ⟨(nerveHomologyEquiv cover k 0).symm ≪≫ₗ e⟩

variable {k}

/-- **Example** for `ConicCover.nerveHomologyEquiv` with walls that are not empty:
`Hⁿ([0, 1]; k) = 0` for `n ≠ 0`. -/
theorem ext_kI_eq_zero {n : ℕ} (hn : n ≠ 0) (a : Ext.{0} (kI k) (kI k) n) : a = 0 := by
  have : Injective (ModuleCat.of k k) := injective_of_isSemisimpleRing _
  have h := ModuleCat.subsingleton_of_isZero (exactAt_constDiagram_of_insert_mem (R := k)
    insert_zero_mem_faces (Nat.cast_ne_zero.2 hn)).isZero_homology
  exact (nerveHomologyEquiv cover k n).symm.injective (Subsingleton.elim _ _)

variable (k) in
/-- **Example** for `ConicCover.LocalModel.const` with walls that are not empty. The algebra of the
shifted endomorphisms of the constant sheaf on `[0, 1]` is the cohomology algebra of the local
endomorphisms of the constant diagram on the nerve. -/
noncomputable def shiftedEndEquiv [HasDerivedCategory.{w₁} (ModuleSheaf k I)]
    [HasDerivedCategory.{w₂} ((nerve segmentSet).faces ⥤ ModuleSheaf k I)]
    [HasDerivedCategory.{w₃} (ModuleCat.{0} k)]
    [HasDerivedCategory.{w₄} ((nerve segmentSet).faces ⥤ ModuleCat.{0} k)] :
    EndCohomology (LocalModel.const cover k).family ≃ₐ[k]
      ShiftedEnd ((DerivedCategory.singleFunctor (ModuleSheaf k I) 0).obj (kI k)) :=
  LocalModel.endEquiv (LocalModel.const cover k)

end ConicCover.WallNerve
