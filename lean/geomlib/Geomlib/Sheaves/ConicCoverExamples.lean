/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCohomology
import Geomlib.Sheaves.HomotopyInvarianceExamples
import Geomlib.Sheaves.LocalExtExamples
import Geomlib.Sheaves.TopologicalConeExamples

/-!
# Coverings by cones, examples

* `TopologicalCone.ofSegment p q`: the segment between two points of `[0, 1]`, as a cone with the
  vertex `p` and the base `{q}`.
* `ConicCover.Halves.cover`: the covering of `[0, 1]` by `[0, 1/2]` and `[1/2, 1]`, as cones with
  the vertices `0` and `1`. The intersection is the point `1/2`.
* `ConicCover.Halves.nonempty_ext_openInterval_equiv`, `ConicCover.Halves.ext_openInterval_eq_zero`:
  the sheaf that is `k` on `(0, 1)` and zero at the end points is conic for this covering, and its
  model is zero except at the edge of the nerve. So its cohomology is `k` in degree `1` and zero in
  the other degrees. For degree `1` this agrees with
  `ModuleSheaf.Interval.nonempty_ext_openInterval_equiv`, which has another proof.
* `ConicCover.Halves.nonempty_ext_point_openInterval_equiv`,
  `ConicCover.Halves.ext_point_openInterval_eq_zero`: the extensions of the sheaf that is `k` at the
  point `0` by this sheaf.
* `TopologicalCone.exists_isConic_isZero_stalk_vertex`: a counterexample. It is necessary that the
  base of the cone `A_I` is covered by further sets of the covering.
-/

open CategoryTheory Limits TopologicalSpace Topology Abelian Finset LinearMap

universe u

/-! ### A diagram with one module -/

namespace FaceDiagram

variable {ι : Type u} [LinearOrder ι] {R : Type u} [Ring R] {S : Set (Finset ι)}
  {M : S ⥤ ModuleCat.{u} R} {L : S}

private theorem cobd_eq_zero_of_isZero (h : ∀ J ≠ L, IsZero (M.obj J)) : cobd M = 0 := by
  refine LinearMap.ext fun m => funext fun J => (cobd_apply m J).trans (sum_eq_zero fun i hi => ?_)
  by_cases hJ : J = L
  · by_cases hS : J.1.erase i ∈ S
    · have h1 : (⟨_, hS⟩ : S) ≠ L := fun h' => by
        have h2 : J.1.erase i = J.1 :=
          (congrArg Subtype.val h').trans (congrArg Subtype.val hJ.symm)
        exact notMem_erase i J.1 (h2.symm ▸ hi)
      have := ModuleCat.subsingleton_of_isZero (h _ h1)
      rw [res_apply (I := ⟨_, hS⟩) (erase_subset _ _), Subsingleton.elim (m _) 0, map_zero,
        smul_zero]
    · rw [res_eq_zero J hS, LinearMap.zero_apply, smul_zero]
  · have := ModuleCat.subsingleton_of_isZero (h J hJ)
    exact Subsingleton.elim _ _

/-- A diagram of vector spaces that is zero except at `L` and has the value `k` at `L` is isomorphic
to `pointDiagram k L`. -/
theorem nonempty_iso_pointDiagram {k : Type u} [Field k] {M : S ⥤ ModuleCat.{u} k}
    (h : ∀ J ≠ L, IsZero (M.obj J)) (e : M.obj L ≅ .of k k) :
    Nonempty (M ≅ pointDiagram k L) := by
  classical
  have h' (J : S) (hJ : J ≠ L) : IsZero ((pointDiagram k L).obj J) :=
    have : Subsingleton ((pointDiagram k L).obj J) :=
      ⟨fun a b => (pointDiagram_eq_zero hJ a).trans (pointDiagram_eq_zero hJ b).symm⟩
    ModuleCat.isZero_of_subsingleton _
  let e₀ : (pointDiagram k L).obj L ≅ .of k k := (LinearEquiv.ofBijective (pointCoeff k L)
    ⟨Subtype.val_injective, fun c => ⟨⟨c, fun h => (h rfl).elim⟩, rfl⟩⟩).toModuleIso
  let f (J : S) : M.obj J ≅ (pointDiagram k L).obj J :=
    if hJ : J = L then eqToIso (by rw [hJ]) ≪≫ e ≪≫ e₀.symm ≪≫ eqToIso (by rw [hJ])
    else (h J hJ).iso (h' J hJ)
  refine ⟨NatIso.ofComponents f fun {I J} g => ?_⟩
  by_cases hI : I = L
  · by_cases hJ : J = L
    · subst hI
      subst hJ
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]
    · exact (h' J hJ).eq_of_tgt _ _
  · exact (h I hI).eq_of_src _ _

variable [S.OrdConnected]

/-- If a diagram is zero except at `L`, then its cohomology in degree `dim L` is the module at
`L`. -/
theorem nonempty_homology_equiv_of_isZero (h : ∀ J ≠ L, IsZero (M.obj J)) :
    Nonempty ((cechFunctor.obj M).homology (dim L.1) ≃ₗ[R] M.obj L) := by
  have h0 := cobd_eq_zero_of_isZero h
  refine ⟨gradedComplexHomologyEquivOfSurjective (hDD := cobd_mul_self M)
    (LinearMap.proj L ∘ₗ Submodule.subtype _) (fun a => ?_) fun x => ⟨fun hx => ?_, ?_⟩⟩
  · classical
    refine ⟨⟨(Pi.single L a : ∀ J : S, M.obj J), mem_cochains_iff.2 fun J hJ =>
      Pi.single_eq_of_ne (M := fun J : S => M.obj J) ?_ a, ?_⟩,
      Pi.single_eq_same (M := fun J : S => M.obj J) L a⟩
    · rintro rfl
      exact hJ rfl
    · rw [h0]
      rfl
  · refine ⟨0, Submodule.zero_mem _, (map_zero _).trans (funext fun J => ?_)⟩
    by_cases hJ : J = L
    · subst hJ
      exact hx.symm
    · have := ModuleCat.subsingleton_of_isZero (h J hJ)
      exact Subsingleton.elim _ _
  · rintro ⟨y, -, hy⟩
    exact (congrFun hy L).symm.trans (congrFun (LinearMap.congr_fun h0 y) L)

/-- If a diagram is zero except at `L`, then its cohomology in the degrees `p ≠ dim L` is zero. -/
theorem exactAt_of_isZero (h : ∀ J ≠ L, IsZero (M.obj J)) {p : ℤ} (hp : p ≠ dim L.1) :
    (cechFunctor.obj M).ExactAt p := by
  refine exactAt_cechFunctor_iff.2 fun m hm _ => ⟨0, Submodule.zero_mem _, ?_⟩
  refine (map_zero _).trans (funext fun J => ?_)
  by_cases hJ : J = L
  · exact (mem_cochains_iff.1 hm J fun h' => hp (h'.symm.trans (by rw [hJ]))).symm
  · have := ModuleCat.subsingleton_of_isZero (h J hJ)
    exact Subsingleton.elim _ _

end FaceDiagram

/-! ### The interval -/

namespace TopologicalCone

open ModuleSheaf.Interval

/-- **Example** for `TopologicalCone.ofContinuous`. The segment between the points `p` and `q` of
`[0, 1]` is a cone with the vertex `p` and the base `{q}`. -/
noncomputable def ofSegment (p q : unitInterval) (h : p ≠ q) : TopologicalCone I :=
  ofContinuous (X := I) p {q} isCompact_singleton
    (fun x => ⟨AffineMap.lineMap (p : ℝ) (q : ℝ) (x.2 : ℝ),
      (convex_Icc (0 : ℝ) 1).lineMap_mem p.2 q.2 x.2.2⟩)
    (by fun_prop) (fun _ => Subtype.ext (AffineMap.lineMap_apply_zero _ _))
    (fun b => Subtype.ext ((AffineMap.lineMap_apply_one _ _).trans
      (congrArg Subtype.val b.2.symm)))
    (fun x y _ _ hxy => Prod.ext (Subsingleton.elim _ _) (Subtype.ext
      (AffineMap.lineMap_injective ℝ (fun h' => h (Subtype.ext h')) (congrArg Subtype.val hxy))))
    fun x hx hp => hx (Subtype.ext (AffineMap.lineMap_injective ℝ
      (fun h' => h (Subtype.ext h')) ((congrArg Subtype.val hp).trans
        (AffineMap.lineMap_apply_zero _ _).symm)))

theorem mem_carrier_ofSegment {p q : unitInterval} (h : p ≠ q) {x : I} :
    x ∈ (ofSegment p q h).carrier ↔ x ∈ Set.uIcc p q := by
  have h1 : x ∈ Set.uIcc p q ↔ (x : ℝ) ∈ segment ℝ (p : ℝ) (q : ℝ) := by
    rw [segment_eq_uIcc]
    simp only [Set.mem_uIcc, Subtype.coe_le_coe]
  rw [h1, segment_eq_image_lineMap]
  constructor
  · rintro (rfl | ⟨y, rfl⟩)
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_zero _ _⟩
    · exact ⟨y.2, y.2.2, rfl⟩
  · rintro ⟨t, ht, hx⟩
    exact .inr ⟨(⟨q, rfl⟩, ⟨t, ht⟩), Subtype.ext hx⟩

/-- **A counterexample.** Let `A` be a cone with a base that is not empty. Then there is a sheaf
that is conic for `A` and zero outside `A`, not zero, and has the stalk zero at the vertex. For the
sheaves that are conic for a covering this is not possible, see
`ConicCover.isZero_of_isZero_stalk_vertex`. So one cannot omit in the definition of `ConicCover`
that the base of `A_I` lies in further sets of the covering: if `A` is the whole space, then this
one set with an empty wall satisfies the other conditions. -/
theorem exists_isConic_isZero_stalk_vertex (k : Type u) [Ring k] [Nontrivial k] {X : TopCat.{u}}
    (A : TopologicalCone X) (hA : A.base.Nonempty) :
    ∃ F : ModuleSheaf k X, A.conicOn k F ∧ IsZero ((ModuleSheaf.stalk k A.vertex).obj F) ∧
      ¬ IsZero F := by
  have h : (⟨{A.vertex}, A.isClosed_vertex⟩ : Closeds X) ≤ A.carrier := fun x hx => by
    obtain rfl : x = A.vertex := hx
    exact A.vertex_mem
  let G := (ModuleSheaf.const k X).obj (.of k k)
  have hF := conicOnRays_restrictDiff_const A h (.of k k)
  refine ⟨(ModuleSheaf.restrictDiff k h).obj G, ⟨hF.1, ModuleSheaf.supportedOn_mono
    Set.sdiff_subset _ hF.2⟩, hF.2 _ fun h' => h'.2 rfl, fun h0 => ?_⟩
  obtain ⟨b, hb⟩ := hA
  have hb' : b ≠ A.vertex := by
    have h1 := (A.ray_mem (⟨b, hb⟩, ⟨1, Set.right_mem_Ioc.2 one_pos⟩)).2
    rwa [A.ray_one] at h1
  obtain ⟨e⟩ := ModuleSheaf.nonempty_stalk_restrictDiff_iso h G (A.base_subset hb) hb'
  have h2 : IsZero (ModuleCat.of k k) := (((ModuleSheaf.stalk k b).map_isZero h0).of_iso
    e.symm).of_iso ((ModuleSheaf.constStalkIso k b).app _).symm
  exact not_subsingleton k (ModuleCat.subsingleton_of_isZero h2)

end TopologicalCone

/-! ### The covering of the interval by its halves -/

namespace ConicCover.Halves

open unitInterval (half)
open ModuleSheaf ModuleSheaf.Interval TopologicalCone FaceDiagram

/-- The sets `[0, 1/2]` and `[1/2, 1]`. -/
def halfSet (a : Fin 2) : Set I := if a = 0 then {x | x ≤ half} else {x | half ≤ x}

theorem mem_halfSet_zero {x : I} : x ∈ halfSet 0 ↔ x ≤ half := Iff.rfl

theorem mem_halfSet_one {x : I} : x ∈ halfSet 1 ↔ half ≤ x := Iff.rfl

theorem zero_ne_half : (0 : unitInterval) ≠ half := fun h => by
  have := congrArg Subtype.val h
  norm_num at this

theorem one_ne_half : (1 : unitInterval) ≠ half := fun h => by
  have := congrArg Subtype.val h
  norm_num at this

theorem half_ne_one : half ≠ (1 : unitInterval) := one_ne_half.symm

/-- The set `[0, 1/2]` is a cone with the vertex `0`, the set `[1/2, 1]` is a cone with the vertex
`1`, and the intersection is a point. -/
noncomputable def halfCone (J : Finset (Fin 2)) : TopologicalCone I :=
  if 0 ∈ J then if 1 ∈ J then point (X := I) half isClosed_singleton else
    ofSegment 0 half zero_ne_half
  else ofSegment 1 half one_ne_half

/-- The three faces of the nerve. -/
theorem faces_cases (J : (nerve halfSet).faces) : J.1 = {0, 1} ∨ J.1 = {0} ∨ J.1 = {1} := by
  have h : ∀ J : Finset (Fin 2), J.Nonempty → J = {0, 1} ∨ J = {0} ∨ J = {1} := by decide
  exact h J.1 J.2.1

theorem uIcc_zero_half : Set.uIcc (0 : unitInterval) half = Set.Icc 0 half :=
  Set.uIcc_of_le (bot_le : (0 : unitInterval) ≤ half)

theorem uIcc_one_half : Set.uIcc (1 : unitInterval) half = Set.Icc half 1 :=
  Set.uIcc_of_ge (le_top : half ≤ (1 : unitInterval))

theorem mem_carrier_halfCone (J : (nerve halfSet).faces) (x : I) :
    x ∈ (halfCone J.1).carrier ↔ ∀ a ∈ J.1, x ∈ halfSet a := by
  obtain h | h | h := faces_cases J <;> rw [h]
  · simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact le_antisymm_iff (α := unitInterval)
  · simp only [mem_singleton, forall_eq]
    refine (mem_carrier_ofSegment zero_ne_half).trans ?_
    rw [uIcc_zero_half]
    exact and_iff_right (bot_le : (0 : unitInterval) ≤ x)
  · simp only [mem_singleton, forall_eq]
    refine (mem_carrier_ofSegment one_ne_half).trans ?_
    rw [uIcc_one_half]
    exact and_iff_left (le_top : x ≤ (1 : unitInterval))

theorem mem_base_halfCone (J : (nerve halfSet).faces) (x : I) :
    x ∈ (halfCone J.1).base ↔ (∀ a ∈ J.1, x ∈ halfSet a) ∧ ∃ a ∉ J.1, x ∈ halfSet a := by
  have h1 : x = half ↔ x ≤ half ∧ half ≤ x := le_antisymm_iff (α := unitInterval)
  obtain h | h | h := faces_cases J <;> rw [h]
  · refine ⟨fun hx => hx.elim, fun ⟨_, a, ha, _⟩ => ?_⟩
    fin_cases a
    exacts [(ha (by decide)).elim, (ha (by decide)).elim]
  · simp only [mem_singleton, forall_eq]
    refine h1.trans (and_congr_right fun _ => ⟨fun hx => ⟨1, by decide, hx⟩, fun ⟨a, ha, hx⟩ => ?_⟩)
    fin_cases a
    exacts [(ha rfl).elim, hx]
  · simp only [mem_singleton, forall_eq]
    refine (h1.trans and_comm).trans
      (and_congr_right fun _ => ⟨fun hx => ⟨0, by decide, hx⟩, fun ⟨a, ha, hx⟩ => ?_⟩)
    fin_cases a
    exacts [hx, (ha rfl).elim]

/-- **Example** for `ConicCover.ofFamily`. The covering of `[0, 1]` by `[0, 1/2]` and `[1/2, 1]`.
The walls are empty. -/
noncomputable def cover : ConicCover (nerve halfSet).faces I :=
  ofFamily halfSet (fun x => (le_total x half).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩)
    (fun J => halfCone J.1) mem_carrier_halfCone (fun _ => ⊥)
    (fun J x => (or_iff_left fun h => h).trans (mem_base_halfCone J x)) fun _ _ _ _ h => h.elim

variable {k : Type} [Field k]

/-- The rays of the cones do not contain the points `0` and `1`. -/
theorem ray_cover_notMem_ends (J : (nerve halfSet).faces) (x) :
    (cover.cone J).ray x ∉ ends := by
  suffices ∀ y ∈ Set.range (halfCone J.1).ray, y ∉ ends from this _ ⟨x, rfl⟩
  have h1 {p q : unitInterval} (h : p ≠ q) (x) :
      (ofSegment p q h).ray x ∈ Set.uIcc p q ∧ (ofSegment p q h).ray x ≠ p :=
    ⟨(mem_carrier_ofSegment h).1 ((ofSegment p q h).ray_mem x).1, ((ofSegment p q h).ray_mem x).2⟩
  obtain h | h | h := faces_cases J <;> rw [h]
  · exact fun y ⟨x, _⟩ => x.1.2.elim
  · rintro _ ⟨x, rfl⟩ hx
    obtain ⟨h2, h3⟩ := h1 zero_ne_half x
    rw [uIcc_zero_half] at h2
    exact hx.elim (fun h' => half_ne_one (le_antisymm le_top ((show _ = _ from h') ▸ h2.2))) h3
  · rintro _ ⟨x, rfl⟩ hx
    obtain ⟨h2, h3⟩ := h1 one_ne_half x
    rw [uIcc_one_half] at h2
    exact hx.elim h3 fun h' => zero_ne_half (le_antisymm bot_le ((show _ = _ from h') ▸ h2.1))

/-- The sheaf that is `k` on `(0, 1)` and zero at the end points is conic for the covering. -/
theorem isConic_openInterval : cover.isConic k (openInterval k) := fun J =>
  isConic_restrictDiff ((cover.cone J).isConic_const _) _ (fun _ _ _ _ => trivial)
    fun b t _ h => absurd h (ray_cover_notMem_ends J (b, t))

/-- The sheaf that is `k` at the point `0` and zero at the other points is conic for the
covering. -/
theorem isConic_point : cover.isConic k ((restrictClosed k (pt 0)).obj (kI k)) := fun J =>
  isConic_restrictClosed ((cover.cone J).isConic_const _)
    fun b t _ h => absurd (pt_zero_le h) (ray_cover_notMem_ends J (b, t))

/-- The face of the nerve that belongs to the intersection of the two cover. -/
def edge : (nerve halfSet).faces :=
  ⟨{0, 1}, insert_nonempty _ _, half,
    fun a _ => by fin_cases a <;> exact le_refl half⟩

/-- The model of the sheaf is zero except at the intersection. -/
theorem isZero_model_openInterval (M : cover.SheafModel (openInterval k))
    (J : (nerve halfSet).faces) (hJ : J ≠ edge) : IsZero (M.diagram.obj J) := by
  refine IsZero.of_iso (isZero_stalk_openInterval ?_) (M.stalkIso J)
  change (halfCone J.1).vertex = 0 ∨ (halfCone J.1).vertex = 1
  obtain h | h | h := faces_cases J
  · exact (hJ (Subtype.ext h)).elim
  · rw [h]
    exact .inl rfl
  · rw [h]
    exact .inr rfl

/-- **Example** for `ConicCover.cechHomologyEquiv`. The cohomology of `[0, 1]` in degree `1` with
coefficients in the sheaf that is `k` on `(0, 1)` and zero at the end points is `k`. For another
proof see `ModuleSheaf.Interval.nonempty_ext_openInterval_equiv`. -/
theorem nonempty_ext_openInterval_equiv :
    Nonempty (Ext.{0} (kI k) (openInterval k) 1 ≃ₗ[k] k) := by
  let M := SheafModel.ofIsConic (isConic_openInterval (k := k))
  have (J : _) : Injective (M.diagram.obj J) := injective_of_isSemisimpleRing _
  obtain ⟨e⟩ := nonempty_homology_equiv_of_isZero (isZero_model_openInterval M)
  have hd : dim edge.1 = ((1 : ℕ) : ℤ) := by decide
  rw [hd] at e
  obtain ⟨e'⟩ := nonempty_stalk_openInterval_iso (k := k) zero_ne_half.symm half_ne_one
  exact ⟨(cechHomologyEquiv isConic_openInterval M 1).symm ≪≫ₗ e ≪≫ₗ
    (M.stalkIso edge ≪≫ e').toLinearEquiv⟩

/-- In the other degrees the cohomology is zero. -/
theorem ext_openInterval_eq_zero {n : ℕ} (hn : n ≠ 1) (a : Ext.{0} (kI k) (openInterval k) n) :
    a = 0 := by
  let M := SheafModel.ofIsConic (isConic_openInterval (k := k))
  have (J : _) : Injective (M.diagram.obj J) := injective_of_isSemisimpleRing _
  have hd : (n : ℤ) ≠ dim edge.1 := fun h => hn (Int.ofNat_inj.1 (h.trans (by decide)))
  have h := ModuleCat.subsingleton_of_isZero
    (exactAt_of_isZero (isZero_model_openInterval M) hd).isZero_homology
  exact (cechHomologyEquiv isConic_openInterval M n).symm.injective.subsingleton.elim _ _

/-- The vertex `0` of the nerve. -/
def left : (nerve halfSet).faces :=
  ⟨{0}, singleton_nonempty _, 0, fun a ha => by
    rw [mem_singleton.1 ha]
    exact (bot_le : (0 : unitInterval) ≤ half)⟩

/-- The model of the sheaf `k` at the point `0` is zero except at the vertex `0` of the nerve. -/
theorem isZero_model_point (M : cover.SheafModel ((restrictClosed k (pt 0)).obj (kI k)))
    (J : (nerve halfSet).faces) (hJ : J ≠ left) : IsZero (M.diagram.obj J) := by
  refine IsZero.of_iso (supportedOn_restrictClosed (pt 0) (kI k) _ ?_) (M.stalkIso J)
  change (halfCone J.1).vertex ≠ 0
  obtain h | h | h := faces_cases J
  · rw [h]
    exact zero_ne_half.symm
  · exact (hJ (Subtype.ext h)).elim
  · rw [h]
    exact one_ne_zero

/-- The diagram with the value `k` at the vertex `0` is a model of the sheaf that is `k` at the
point `0`. -/
theorem exists_model_point : ∃ M : cover.SheafModel ((restrictClosed k (pt 0)).obj (kI k)),
    M.diagram = pointDiagram k left := by
  have h := isIso_stalk_toRestrictClosed (k := k) (pt 0) (kI k) (x := (0 : unitInterval)) rfl
  let M := SheafModel.ofIsConic (isConic_point (k := k))
  obtain ⟨e⟩ := nonempty_iso_pointDiagram (isZero_model_point M) (M.stalkIso left ≪≫
    (@asIso _ _ _ _ _ h).symm ≪≫ (constStalkIso k (X := I) 0).app (.of k k))
  exact ⟨M.ofIso e.symm, rfl⟩

/-- The diagram with the value `k` at the edge is a model of the sheaf that is `k` on `(0, 1)`. -/
theorem exists_model_openInterval : ∃ M : cover.SheafModel (openInterval k),
    M.diagram = pointDiagram k edge := by
  let M := SheafModel.ofIsConic (isConic_openInterval (k := k))
  obtain ⟨e₀⟩ := nonempty_stalk_openInterval_iso (k := k) zero_ne_half.symm half_ne_one
  obtain ⟨e⟩ := nonempty_iso_pointDiagram (isZero_model_openInterval M) (M.stalkIso edge ≪≫ e₀)
  exact ⟨M.ofIso e.symm, rfl⟩

/-- **Example** for `ConicCover.extEquiv`. The extensions of the sheaf that is `k` at the point `0`
by the sheaf that is `k` on `(0, 1)` are a vector space of dimension `1`. -/
theorem nonempty_ext_point_openInterval_equiv :
    Nonempty (Ext.{0} ((restrictClosed k (pt 0)).obj (kI k)) (openInterval k) 1 ≃ₗ[k] k) := by
  have := HasExt.standard ((nerve halfSet).faces ⥤ ModuleCat.{0} k)
  obtain ⟨M, hM⟩ := exists_model_point (k := k)
  obtain ⟨M', hM'⟩ := exists_model_openInterval (k := k)
  have e := extEquiv isConic_point isConic_openInterval M M' 1
  rw [hM, hM'] at e
  exact ⟨e ≪≫ₗ extPointDiagramEquiv (I₀ := left) (J₀ := edge)
    (show ({0} : Finset (Fin 2)) ⊆ {0, 1} by decide) (by decide)⟩

/-- In the other degrees there are no extensions. -/
theorem ext_point_openInterval_eq_zero {n : ℕ} (hn : n ≠ 1)
    (a : Ext.{0} ((restrictClosed k (pt 0)).obj (kI k)) (openInterval k) n) : a = 0 := by
  have := HasExt.standard ((nerve halfSet).faces ⥤ ModuleCat.{0} k)
  obtain ⟨M, hM⟩ := exists_model_point (k := k)
  obtain ⟨M', hM'⟩ := exists_model_openInterval (k := k)
  have e := extEquiv isConic_point isConic_openInterval M M' n
  rw [hM, hM'] at e
  have := subsingleton_ext_pointDiagram (k := k) (I₀ := left) (J₀ := edge) (n := n) fun h =>
    hn (by
      have h1 : dim edge.1 = 1 := by decide
      have h2 : dim left.1 = 0 := by decide
      lia)
  exact e.injective.subsingleton.elim _ _

end ConicCover.Halves
