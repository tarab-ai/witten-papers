/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.PerverseClopenExamples

/-!
# Examples with two supports for perverse sheaves and the decomposition theorem

Let `x` be an isolated point of `X`, and let the complement of `{x}` be connected. We give the
complement the dimension `N` and the point the dimension `0`. The perverse sheaves for the family
`∅`, `{x}`, `{x}ᶜ`, `X` have two possible strict supports, `{x}` and `{x}ᶜ`. We give a complex `F`
for which the decomposition theorem holds and both supports occur, and we apply the theorems on the
stalk at `x` to `F` and to a complex with the single support `{x}ᶜ`.

## Main definitions

* `PerverseTwoSupportsExamples.pointFamily`: the family of closed sets.
* `PerverseTwoSupportsExamples.perverse₂`: the perverse t-structure.
* `PerverseTwoSupportsExamples.atPoint`, `PerverseTwoSupportsExamples.atRest`,
  `PerverseTwoSupportsExamples.atBoth`: the constant sheaves on the two strata, as perverse sheaves,
  and their direct sum.
* `PerverseTwoSupportsExamples.twoSupports`: the complex `F`.

## Main results

* `PerverseTwoSupportsExamples.decompositionTheorem_twoSupports`: the decomposition theorem holds.
* `PerverseTwoSupportsExamples.mem_of_hasSupportsIn_twoSupports`: both supports occur.
* `PerverseTwoSupportsExamples.bijective_stalk_map_atBoth`: the summand with the support `x`.
* `PerverseTwoSupportsExamples.stalk_projPoint_eq_zero`,
  `PerverseTwoSupportsExamples.projPoint_ne_zero`: an endomorphism of a perverse sheaf that is not
  zero, but zero on the stalks at all points different from `x`.

If `x` is an isolated point, then the morphisms of perverse sheaves extend from the complement of
`x` (`PerverseTwoSupportsExamples.existsUnique_extension`).
-/

open CategoryTheory Limits Pretriangulated Triangulated TopologicalSpace DerivedCategory

universe w w' v u

/-! ### Complexes whose homology sheaves are local systems -/

namespace ModuleSheaf

variable {k : Type u} [Field k] {X : TopCat.{u}} {T : Set X}

variable [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]

/-- The complexes whose homology sheaves are local systems on `T`. -/
def HasLocalSystemsOn (T : Set X) (K : DerivedCategory (ModuleSheaf k X)) : Prop :=
  ∀ n, IsLocalSystemOn T ((homologyFunctor _ n).obj K)

private theorem HasLocalSystemsOn.biprod {K L : DerivedCategory (ModuleSheaf k X)}
    (hK : HasLocalSystemsOn T K) (hL : HasLocalSystemsOn T L) :
    HasLocalSystemsOn T (K ⊞ L) := fun n =>
  have : PreservesBinaryBiproducts (homologyFunctor (ModuleSheaf k X) n) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  ((hK n).biprod (hL n)).of_iso ((homologyFunctor (ModuleSheaf k X) n).mapBiprod K L).symm

private theorem HasLocalSystemsOn.shift {K : DerivedCategory (ModuleSheaf k X)}
    (hK : HasLocalSystemsOn T K) (a : ℤ) : HasLocalSystemsOn T (K⟦a⟧) := fun n =>
  (hK (n + a)).of_iso (((homologyFunctor (ModuleSheaf k X) 0).shiftIso a n (n + a)
    (add_comm a n)).app K).symm

/-- The restriction of a complex to `Z`, extended by zero, on a set `T` that is contained in `Z` or
in the complement of `Z`. -/
private theorem HasLocalSystemsOn.restrictClosed {K : DerivedCategory (ModuleSheaf k X)}
    (hK : HasLocalSystemsOn T K) {Z : Closeds X} (hT : T ⊆ Z ∨ T ⊆ (Z : Set X)ᶜ) :
    HasLocalSystemsOn T ((derivedRestrictClosed k Z).obj K) :=
  fun n => by
  let H := homologyFunctor (ModuleSheaf k X) n
  obtain hT | hT := hT
  · have h1 : IsIso ((pullback k (subsetIncl T)).map (H.map (toDerivedRestrictClosed Z K))) :=
      (isIso_iff_stalk _).2 fun t => (NatIso.isIso_map_iff (pullbackStalkIso k (subsetIncl T) t)
        (H.map (toDerivedRestrictClosed Z K))).2
          (isIso_stalkHomology_toDerivedRestrictClosed (hT t.2) K n)
    exact IsLocalSystem.of_iso (hK n)
      (asIso ((pullback k (subsetIncl T)).map (H.map (toDerivedRestrictClosed Z K))))
  · exact isLocalSystem_of_isZero ((isZero_iff_stalk _).2 fun t =>
      (isZero_stalkHomology_restrictClosed (hT t.2) K n).of_iso
        ((pullbackStalkIso k (subsetIncl T) t).app _))

end ModuleSheaf

namespace PerverseTwoSupportsExamples

open ModuleSheaf PerverseTStructure LefschetzExamples ClosedFamily

/-! ### The family -/

section Family

variable {X : TopCat.{u}} (x : X) (N : ℕ)

open Classical in
/-- The family that consists of `∅`, `{x}`, the complement of `{x}` and `X`, as far as these sets
are closed. The sets that contain a point different from `x` have the dimension `N`, the other sets
have the dimension `0`. -/
noncomputable def pointFamily : ClosedFamily X where
  sets :=
    { carrier := {a | (∀ y ≠ x, y ∈ a) ∨ ∀ y ≠ x, y ∉ a}
      supClosed' := by
        rintro a (ha | ha) b (hb | hb)
        · exact .inl fun y hy => .inl (ha y hy)
        · exact .inl fun y hy => .inl (ha y hy)
        · exact .inl fun y hy => .inr (hb y hy)
        · exact .inr fun y hy h => h.elim (ha y hy) (hb y hy)
      infClosed' := by
        rintro a (ha | ha) b (hb | hb)
        · exact .inl fun y hy => ⟨ha y hy, hb y hy⟩
        · exact .inr fun y hy h => hb y hy h.2
        · exact .inr fun y hy h => ha y hy h.1
        · exact .inr fun y hy h => ha y hy h.1 }
  bot_mem := .inr fun _ _ h => h
  dim a := if ∀ y ≠ x, y ∉ (a : Closeds X) then 0 else N
  dim_sup a b := by
    have h : (∀ y ≠ x, y ∉ ((a ⊔ b : _) : Closeds X)) ↔
        (∀ y ≠ x, y ∉ (a : Closeds X)) ∧ ∀ y ≠ x, y ∉ (b : Closeds X) :=
      ⟨fun h => ⟨fun y hy h' => h y hy (.inl h'), fun y hy h' => h y hy (.inr h')⟩,
        fun h y hy h' => h'.elim (h.1 y hy) (h.2 y hy)⟩
    simp only [h]
    split_ifs <;> simp_all

variable {x N}

/-- The set `{x}`, if it is closed. -/
def point (hx : IsClosed ({x} : Set X)) : (pointFamily x N).sets :=
  ⟨⟨{x}, hx⟩, .inr fun _ hy h => hy h⟩

theorem dim_point (hx : IsClosed ({x} : Set X)) : (pointFamily x N).dim (point hx) = 0 :=
  ite_eq_left fun _ hy h => hy h

/-- The complement of `{x}`, if it is closed. -/
def rest (hx : IsOpen ({x} : Set X)) : (pointFamily x N).sets :=
  ⟨⟨{x}ᶜ, hx.isClosed_compl⟩, .inl fun _ hy => hy⟩

theorem dim_rest (hx : IsOpen ({x} : Set X)) {y : X} (hy : y ≠ x) :
    (pointFamily x N).dim (rest hx) = N :=
  ite_eq_right fun h => h y hy hy

/-- **Example** for `ClosedFamily.IsFiniteClopen` with two supports: `x` is an isolated point. -/
theorem isFiniteClopen_pointFamily (hx : IsClopen ({x} : Set X)) :
    (pointFamily x N).IsFiniteClopen where
  finite := by
    refine Finite.of_injective (β := Prop × Prop)
      (fun a => (x ∈ (a : Closeds X), ∀ y ≠ x, y ∈ (a : Closeds X))) fun a b h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Subtype.ext (Closeds.ext (Set.ext fun y => ?_))
    obtain rfl | hy := eq_or_ne y x
    · exact iff_of_eq h1
    · obtain ha | ha := a.2 <;> obtain hb | hb := b.2
      · exact iff_of_true (ha y hy) (hb y hy)
      · exact iff_of_true (ha y hy) (h2.mp ha y hy)
      · exact iff_of_true (h2.mpr hb y hy) (hb y hy)
      · exact iff_of_false (ha y hy) (hb y hy)
  isOpen a := by
    obtain ha | ha := a.2
    · by_cases h : x ∈ (a : Closeds X)
      · convert isOpen_univ
        exact Set.eq_univ_of_forall fun y => by
          obtain rfl | hy := eq_or_ne y x
          exacts [h, ha y hy]
      · convert hx.1.isOpen_compl
        exact Set.ext fun y => ⟨fun hy hyx => h (hyx ▸ hy), ha y⟩
    · by_cases h : x ∈ (a : Closeds X)
      · convert hx.2
        exact Set.ext fun y => ⟨fun hy => by_contra fun hyx => ha y hyx hy, fun hy => hy ▸ h⟩
      · convert isOpen_empty
        exact Set.eq_empty_of_forall_notMem fun y hy => by
          obtain rfl | hyx := eq_or_ne y x
          exacts [h hy, ha y hyx hy]
  top_mem := .inl fun _ _ => trivial

variable (hx : IsClopen ({x} : Set X))

/-- The smallest set of the family that contains `x` is `{x}`. -/
theorem index_self : (isFiniteClopen_pointFamily (N := N) hx).index x = point hx.1 :=
  le_antisymm ((isFiniteClopen_pointFamily hx).index_le_iff.2 rfl) fun y hy => by
    obtain rfl : y = x := hy
    exact (isFiniteClopen_pointFamily hx).mem_index y

/-- The smallest set of the family that contains a point `y ≠ x` is `{x}ᶜ`. -/
theorem index_of_ne {y : X} (hy : y ≠ x) :
    (isFiniteClopen_pointFamily (N := N) hx).index y = rest hx.2 := by
  let h := isFiniteClopen_pointFamily (N := N) hx
  refine le_antisymm (h.index_le_iff.2 hy) fun z hz => ?_
  exact (h.index y).2.resolve_right (fun h' => h' y hy (h.mem_index y)) z hz

/-- The strata are `{x}`, `{x}ᶜ` and `∅`. -/
theorem stratum_subset (a : (pointFamily x N).sets) :
    ((isFiniteClopen_pointFamily hx).stratum a : Set X) ⊆ {x} ∨
      ((isFiniteClopen_pointFamily hx).stratum a : Set X) = {x}ᶜ := by
  by_cases h : ∃ y ≠ x, y ∈ (isFiniteClopen_pointFamily hx).stratum a
  · obtain ⟨y, hy, hya⟩ := h
    have h1 : rest hx.2 = a := (index_of_ne hx hy).symm.trans hya
    refine .inr (Set.Subset.antisymm (fun z hz hzx => ?_) fun z hz =>
      (index_of_ne hx hz).trans h1)
    obtain rfl : z = x := hzx
    have h2 : point hx.1 = rest hx.2 := (index_self hx).symm.trans (hz.trans h1.symm)
    have h3 : z ∈ ((rest hx.2 : (pointFamily z N).sets) : Closeds X) := h2 ▸ rfl
    exact h3 rfl
  · exact .inl fun y hy => by_contra fun hyx => h ⟨y, hyx, hy⟩

end Family

/-! ### The complex -/

section Complex

variable (k : Type u) [Field k] [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]
  {X : TopCat.{u}}

/-- The constant sheaf `k` on the closed subset `Z`, extended by zero, in degree `0`. -/
noncomputable abbrev constOn (Z : Closeds X) : DerivedCategory (ModuleSheaf k X) :=
  (derivedRestrictClosed k Z).obj ((singleFunctor _ 0).obj ((const k X).obj (.of k k)))

variable {k}

theorem isZero_stalkHomology_constOn {Z : Closeds X} {y : X} {j : ℤ} (h : y ∉ Z ∨ j ≠ 0) :
    IsZero ((stalkHomology k y j).obj (constOn k Z)) := by
  by_cases hy : y ∈ Z
  · exact (isZero_stalkHomology_restrictClosed_iff hy _ j).2 ((stalk k y).map_isZero
      (isZero_homologyFunctor_singleFunctor_obj (h.resolve_left (not_not.2 hy)) _))
  · exact isZero_stalkHomology_restrictClosed hy _ j

private theorem hasLocalSystemsOn_constOn {Z : Closeds X} {T : Set X}
    (hT : T ⊆ Z ∨ T ⊆ (Z : Set X)ᶜ) :
    HasLocalSystemsOn T (constOn k Z) := by
  refine HasLocalSystemsOn.restrictClosed (fun n => ?_) hT
  obtain rfl | hn := eq_or_ne n 0
  · exact (isLocalSystem_const (.of k k)).isLocalSystemOn T |>.of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).app _).symm
  · exact (isLocalSystem_of_isZero (X := X)
      (isZero_homologyFunctor_singleFunctor_obj hn _)).isLocalSystemOn T

private theorem isZero_biprod {C D : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] {A B : C} (hA : IsZero (F.obj A))
    (hB : IsZero (F.obj B)) : IsZero (F.obj (A ⊞ B)) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    hA.eq_of_tgt (F.map biprod.fst) 0, hB.eq_of_tgt (F.map biprod.snd) 0, zero_comp, zero_comp,
    add_zero]

private theorem isZero_of_biprod {C D : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [Category* D] [Preadditive D] (F : C ⥤ D) {A B : C}
    (h : IsZero (F.obj (A ⊞ B))) : IsZero (F.obj A) ∧ IsZero (F.obj B) := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, ← F.map_id, ← F.map_id,
    ← biprod.inl_fst (X := A) (Y := B), ← biprod.inr_snd (X := A) (Y := B), F.map_comp,
    F.map_comp, h.eq_of_tgt (F.map biprod.inl) 0, h.eq_of_tgt (F.map biprod.inr) 0, zero_comp,
    zero_comp]
  exact ⟨rfl, rfl⟩

theorem isZero_stalkHomology_shift {K : DerivedCategory (ModuleSheaf k X)} {y : X} {a j : ℤ}
    (h : IsZero ((stalkHomology k y (j + a)).obj K)) :
    IsZero ((stalkHomology k y j).obj (K⟦a⟧)) :=
  h.of_iso ((stalk k y).mapIso (((homologyFunctor (ModuleSheaf k X) 0).shiftIso a j (j + a)
    (add_comm a j)).app K))

variable {x : X} (N : ℕ) (hx : IsClopen ({x} : Set X))

variable (k) in
/-- The perverse t-structure for the two supports `x` and `{x}ᶜ`. -/
noncomputable abbrev perverse₂ : PerverseTStructure (pointFamily x N)
    (𝟭 (DerivedCategory (ModuleSheaf k X))) :=
  ofIsFiniteClopen (isFiniteClopen_pointFamily hx)

variable (k) in
/-- The perverse sheaf with the support `x`. -/
noncomputable abbrev atPoint : DerivedCategory (ModuleSheaf k X) := constOn k ⟨{x}, hx.1⟩

variable (k) in
/-- The perverse sheaf with the support `{x}ᶜ`. -/
noncomputable abbrev atRest : DerivedCategory (ModuleSheaf k X) :=
  (constOn k ⟨{x}ᶜ, hx.2.isClosed_compl⟩)⟦(N : ℤ)⟧

variable {N hx}

/-- A complex with stalks only in degree `0` at `x` and only in degree `-N` at the other points is a
perverse sheaf. -/
private theorem mem_heart_of_isZero {K : DerivedCategory (ModuleSheaf k X)}
    (h : ∀ j ≠ 0, IsZero ((stalkHomology k x j).obj K))
    (h' : ∀ y ≠ x, ∀ j ≠ -(N : ℤ), IsZero ((stalkHomology k y j).obj K)) :
    (perverse₂ k N hx).t.IsLE K 0 ∧ (perverse₂ k N hx).t.IsGE K 0 := by
  refine ⟨ofIsFiniteClopen_isLE_iff.2 fun y j hj => ?_,
    ofIsFiniteClopen_isGE_iff.2 fun y j hj => ?_⟩ <;>
  by_cases hy : y = x
  · subst hy
    rw [index_self hx, dim_point] at hj
    exact h j (by lia)
  · rw [index_of_ne hx hy, dim_rest hx.2 hy] at hj
    exact h' y hy j (by lia)
  · subst hy
    rw [index_self hx, dim_point] at hj
    exact h j (by lia)
  · rw [index_of_ne hx hy, dim_rest hx.2 hy] at hj
    exact h' y hy j (by lia)

private theorem isZero_atPoint {y : X} {j : ℤ} (h : y ≠ x ∨ j ≠ 0) :
    IsZero ((stalkHomology k y j).obj (atPoint k hx)) :=
  isZero_stalkHomology_constOn (h.imp_left fun h h' => h h')

private theorem isZero_atRest {y : X} {j : ℤ} (h : y = x ∨ j ≠ -(N : ℤ)) :
    IsZero ((stalkHomology k y j).obj (atRest k N hx)) :=
  isZero_stalkHomology_shift (isZero_stalkHomology_constOn
    (h.imp (fun h h' => h' h) fun h h' => h (by lia)))

variable (k N hx) in
/-- The perverse sheaf that is the direct sum of `atPoint` and `atRest`. -/
noncomputable abbrev atBoth : DerivedCategory (ModuleSheaf k X) := atPoint k hx ⊞ atRest k N hx

instance : (perverse₂ k N hx).t.IsLE (atRest k N hx) 0 :=
  (mem_heart_of_isZero (fun _ _ => isZero_atRest (.inl rfl)) fun _ _ _ hj =>
    isZero_atRest (.inr hj)).1

instance : (perverse₂ k N hx).t.IsGE (atRest k N hx) 0 :=
  (mem_heart_of_isZero (fun _ _ => isZero_atRest (.inl rfl)) fun _ _ _ hj =>
    isZero_atRest (.inr hj)).2

private theorem heart_atBoth : (perverse₂ k N hx).t.IsLE (atBoth k N hx) 0 ∧
    (perverse₂ k N hx).t.IsGE (atBoth k N hx) 0 :=
  mem_heart_of_isZero
    (fun _ hj => isZero_biprod _ (isZero_atPoint (.inr hj)) (isZero_atRest (.inl rfl)))
    fun _ hy _ hj => isZero_biprod _ (isZero_atPoint (.inl hy)) (isZero_atRest (.inr hj))

instance : (perverse₂ k N hx).t.IsLE (atBoth k N hx) 0 := heart_atBoth.1

instance : (perverse₂ k N hx).t.IsGE (atBoth k N hx) 0 := heart_atBoth.2

variable (k N hx) in
/-- The complex `F = M ⊞ Q⟦-1⟧ ⊞ M⟦-2⟧`, where `M = atBoth` has the supports `x` and `{x}ᶜ`, and
`Q = atRest` has the support `{x}ᶜ`. -/
noncomputable abbrev twoSupports : DerivedCategory (ModuleSheaf k X) :=
  threeTerm (atBoth k N hx) (atRest k N hx)

variable (k N hx) in
/-- The operator of degree `2` on `twoSupports`. -/
noncomputable abbrev twoSupportsHom :
    ShiftedHom (twoSupports k N hx) (twoSupports k N hx) (2 : ℤ) := threeTermHom _ _

private theorem isPreconnected_stratum (hc : IsPreconnected ({x}ᶜ : Set X))
    (a : (pointFamily x N).sets) :
    IsPreconnected ((isFiniteClopen_pointFamily hx).stratum a : Set X) :=
  (stratum_subset hx a).elim (fun h => (Set.subsingleton_singleton.anti h).isPreconnected)
    fun h => h ▸ hc

private theorem hasLocalSystemsOn_atPoint {T : Set X} (hT : T ⊆ {x} ∨ T ⊆ {x}ᶜ) :
    HasLocalSystemsOn T (atPoint k hx) := hasLocalSystemsOn_constOn hT

private theorem hasLocalSystemsOn_atRest {T : Set X} (hT : T ⊆ {x} ∨ T ⊆ {x}ᶜ) :
    HasLocalSystemsOn T (atRest k N hx) :=
  (hasLocalSystemsOn_constOn (hT.symm.imp_right fun h => h.trans (compl_compl _).ge)).shift N

/-- **Example** for `PerverseTStructure.DecompositionTheorem` with two supports. -/
theorem decompositionTheorem_twoSupports (hc : IsPreconnected ({x}ᶜ : Set X)) :
    (perverse₂ k N hx).DecompositionTheorem (twoSupportsHom k N hx) 1 where
  bounded := (threeTermDecomposition _ _).bounded
  isLefschetz := isLefschetz_threeTermHom _ _
  isStrictlyDecomposable := isStrictlyDecomposable_ofIsFiniteClopen
    (isPreconnected_stratum (hx := hx) hc)
    fun a =>
      have ha := (stratum_subset (N := N) hx a).imp_right fun h => h.le
      have h1 := hasLocalSystemsOn_atPoint (k := k) (hx := hx) ha
      have h2 := hasLocalSystemsOn_atRest (k := k) (N := N) (hx := hx) ha
      ((h1.biprod h2).biprod (h2.shift (-1))).biprod ((h1.biprod h2).shift (-2))

/-! ### The supports -/

private theorem not_isZero_stalkHomology_constOn {Z : Closeds X} {y : X} (hy : y ∈ Z) :
    ¬ IsZero ((stalkHomology k y 0).obj (constOn k Z)) := fun h => by
  have h1 := (isZero_stalkHomology_restrictClosed_iff hy _ 0).1 h
  have h2 : IsZero (ModuleCat.of k k) := h1.of_iso (((constStalkIso k y).app (.of k k)).symm ≪≫
    (stalk k y).mapIso ((singleFunctorCompHomologyFunctorIso (ModuleSheaf k X) 0).app _).symm)
  exact not_subsingleton k (ModuleCat.isZero_iff_subsingleton.1 h2)

private theorem not_isZero_atBoth_self :
    ¬ IsZero ((stalkHomology k x 0).obj (atBoth k N hx)) := fun h =>
  not_isZero_stalkHomology_constOn (k := k) (Z := ⟨{x}, hx.1⟩) rfl
    (isZero_of_biprod _ h).1

private theorem not_isZero_atBoth_of_ne {y : X} (hy : y ≠ x) :
    ¬ IsZero ((stalkHomology k y (-(N : ℤ))).obj (atBoth k N hx)) := fun h =>
  not_isZero_stalkHomology_constOn (k := k) (Z := ⟨{x}ᶜ, hx.2.isClosed_compl⟩) hy
    ((isZero_of_biprod _ h).2.of_iso ((stalk k y).mapIso
      (((homologyFunctor (ModuleSheaf k X) 0).shiftIso (N : ℤ) (-(N : ℤ)) 0
        (add_neg_cancel _)).app _)).symm)

variable (k N hx) in
/-- `atBoth` as a perverse sheaf. -/
noncomputable def pervBoth : (perverse₂ k N hx).Perv :=
  ⟨atBoth k N hx, (TStructure.mem_heart_iff _ _).2 heart_atBoth⟩

variable (k N hx) in
/-- The complex `Q ⊞ Q⟦-1⟧ ⊞ Q⟦-2⟧`, where `Q = atRest` has the support `{x}ᶜ`. -/
noncomputable abbrev oneSupport : DerivedCategory (ModuleSheaf k X) :=
  threeTerm (atRest k N hx) (atRest k N hx)

/-- The only support of `oneSupport` is `{x}ᶜ`. -/
theorem hasSupportsIn_oneSupport :
    (perverse₂ k N hx).HasSupportsIn (oneSupport k N hx) {rest hx.2} :=
  hasSupportsIn_ofIsFiniteClopen fun a ha y hy n => by
    have h : y = x := by_contra fun h => ha (hy.symm.trans (index_of_ne hx h))
    exact isZero_biprod _ (isZero_biprod _ (isZero_atRest (.inl h))
      (isZero_stalkHomology_shift (isZero_atRest (.inl h))))
      (isZero_stalkHomology_shift (isZero_atRest (.inl h)))

section

variable [∀ U : Opens X, Decidable (x ∈ U)]

variable (k x) in
/-- The skyscraper sheaf `k` at the point `x`. -/
noncomputable abbrev skyscraper : DerivedCategory (ModuleSheaf k X) :=
  (singleFunctor _ 0).obj (skyscraperSheaf x (ModuleCat.of k k))

/-- **Example** for `PerverseTStructure.bijective_stalk_map`, where the point `x` is a support. The
stalk is not zero. -/
theorem bijective_stalk_map_atBoth :
    (Function.Bijective fun g : skyscraper k x ⟶ (pervBoth k N hx).obj =>
      (stalk k x).map ((homologyFunctor (ModuleSheaf k X) 0).map g)) ∧
    ¬ IsZero ((stalk k x).obj ((homologyFunctor _ 0).obj (pervBoth k N hx).obj)) :=
  ⟨bijective_stalk_map (p := perverse₂ k N hx) (δ := skyscraper k x) (b := point hx.1) rfl
    (dim_point _) (Iso.refl _) (decomposition (pervBoth k N hx)), not_isZero_atBoth_self⟩

/-- **Example** for `PerverseTStructure.stalk_map_eq_zero_of_hasSupportsIn`, where the point `x` is
not a support. -/
example {y : X} (hy : y ≠ x) {m : ℤ} (g : ShiftedHom (skyscraper k x) (oneSupport k N hx) m) :
    (stalk k x).map ((homologyFunctor _ 0).map g) = 0 :=
  have hb : (perverse₂ k N hx).t.bounded (oneSupport k N hx) := (threeTermDecomposition _ _).bounded
  stalk_map_eq_zero_of_hasSupportsIn (p := perverse₂ k N hx) (b := point hx.1) rfl (dim_point _)
    (Iso.refl _) hb ((isLefschetz_threeTermHom _ _).nonempty_splitting hb).some
    hasSupportsIn_oneSupport (fun h => by
      have h1 : y ∈ ((point hx.1 : (pointFamily x N).sets) : Closeds X) := by
        rw [Set.mem_singleton_iff.1 h]
        exact hy
      exact hy h1) g

end

/-- **Example** for `PerverseTStructure.isZero_obj_of_retract_of_splitting`: the direct summand
`F' = Q ⊞ Q⟦-1⟧` of `F = oneSupport`. The point `x` is not a support of `F'`, and the projection of
`F` to `F'` is the identity on the stalks at `x`, since these are zero. -/
example {y : X} (hy : y ≠ x) (n : ℤ) :
    IsZero ((decomposition ((perverse₂ k N hx).coh (oneSupport k N hx) n)).obj
      (point hx.1)) := by
  let p := perverse₂ k N hx
  let F' : DerivedCategory (ModuleSheaf k X) := atRest k N hx ⊞ (atRest k N hx)⟦(-1 : ℤ)⟧
  have hb : p.t.bounded (oneSupport k N hx) := (threeTermDecomposition _ _).bounded
  -- the stalks at `x`
  have h0 (m : ℤ) : IsZero ((stalkHomology k x m).obj F') :=
    isZero_biprod _ (isZero_atRest (.inl rfl))
      (isZero_stalkHomology_shift (isZero_atRest (.inl rfl)))
  have h1 (m : ℤ) : IsZero ((stalkHomology k x m).obj (oneSupport k N hx)) :=
    isZero_biprod _ (h0 m) (isZero_stalkHomology_shift (isZero_atRest (.inl rfl)))
  have hne : point (N := N) hx.1 ∉ ({rest hx.2} : Set (pointFamily x N).sets) := fun h => by
    have h2 : y ∈ ((point hx.1 : (pointFamily x N).sets) : Closeds X) := by
      rw [Set.mem_singleton_iff.1 h]
      exact hy
    exact hy h2
  have hS : p.HasSupportsIn F' {rest hx.2} :=
    hasSupportsIn_ofIsFiniteClopen fun a ha z hz m => by
      obtain rfl : z = x := by_contra fun h => ha (hz.symm.trans (index_of_ne hx h))
      exact h0 m
  have hs : ((isFiniteClopen_pointFamily (N := N) hx).stratum (point hx.1) : Set X) ⊆ {x} :=
    fun z hz => by
      have h2 := (isFiniteClopen_pointFamily (N := N) hx).mem_index z
      rwa [mem_part.1 hz] at h2
  have h2 := hasLocalSystemsOn_atRest (k := k) (N := N) (hx := hx) (.inl hs)
  obtain ⟨b, hb', h⟩ := isZero_obj_of_retract_of_splitting
    ((isLefschetz_threeTermHom _ _).nonempty_splitting hb).some hb
    (r := { i := biprod.inl, r := biprod.fst }) hS (decomposition _) hne
    (isGenericLocalSystem_partPerv ⟨x, index_self hx⟩
      (Set.subsingleton_singleton.anti hs).isPreconnected
      ((h2.biprod (h2.shift (-1))).biprod (h2.shift (-2))) n)
  exact h x rfl (fun hxb => hb'.not_ge fun z hz => by rwa [Set.mem_singleton_iff.1 hz])
    fun m => (h1 m).eq_of_src _ _

/-- **Both sets are supports**: a set of supports of `twoSupports` contains `{x}` and `{x}ᶜ`. -/
theorem mem_of_hasSupportsIn_twoSupports {y : X} (hy : y ≠ x) {S : Set (pointFamily x N).sets}
    (hS : (perverse₂ k N hx).HasSupportsIn (twoSupports k N hx) S) :
    point hx.1 ∈ S ∧ rest hx.2 ∈ S := by
  let p := perverse₂ k N hx
  let F := twoSupports k N hx
  -- `H^0(F)` is `atBoth`
  obtain ⟨e⟩ := (threeTermDecomposition (t := p.t) (atBoth k N hx) (atRest k N hx)).nonempty_obj_iso
    0
  let := p.t.hasHeartFullSubcategory
  let e' : (p.coh F 0).obj ≅ atBoth k N hx := (p.t.shiftHeartCohCompιHeart p.Perv 0).app F ≪≫
    (shiftFunctorZero _ ℤ).app _ ≪≫ e.symm
  -- the summand with the support `a` is not zero if `H^0(F)` has a stalk that is not zero
  have key {a : (pointFamily x N).sets} (z : X) (hz : (isFiniteClopen_pointFamily hx).index z = a)
      (j : ℤ) (h : ¬ IsZero ((stalkHomology k z j).obj (atBoth k N hx))) : a ∈ S :=
    by_contra fun ha => h <| by
      have h1 : IsZero (partPerv (p.coh F 0) a) := hS.isZero (decomposition (p.coh F 0)) ha
      exact (isZero_partComplex_iff.1 (p.t.heart.ι.map_isZero h1) z j hz).of_iso
        ((stalkHomology k z j).mapIso e'.symm)
  exact ⟨key x (index_self hx) 0 not_isZero_atBoth_self,
    key y (index_of_ne hx hy) _ (not_isZero_atBoth_of_ne hy)⟩

/-! ### An endomorphism that is seen only at the point `x` -/

variable (k N hx) in
/-- The projection of `atBoth` to the summand with the support `x`, as an endomorphism. -/
noncomputable def projPoint : atBoth k N hx ⟶ atBoth k N hx := biprod.fst ≫ biprod.inl

theorem projPoint_ne_zero : projPoint k N hx ≠ 0 := fun h => by
  have h1 : 𝟙 (atPoint k hx) = 0 := by
    have h2 := congrArg (fun f : atBoth k N hx ⟶ atBoth k N hx => biprod.inl ≫ f ≫ biprod.fst) h
    simpa [projPoint] using h2
  exact not_isZero_stalkHomology_constOn (k := k) (Z := ⟨{x}, hx.1⟩) rfl
    ((stalkHomology k x 0).map_isZero ((IsZero.iff_id_eq_zero _).2 h1))

/-- The projection to the summand with the support `x` is zero on the stalks at the other points. -/
theorem stalk_projPoint_eq_zero [HasDerivedCategory.{w'} (ModuleCat.{u} k)] {y : X} (hy : y ≠ x) :
    (stalk k y).mapDerivedCategory.map (projPoint k N hx) = 0 := by
  have h : IsZero ((stalk k y).mapDerivedCategory.obj (atPoint k hx)) :=
    (isZero_iff_homology _).2 fun n => (isZero_atPoint (.inl hy)).of_iso
      (((stalk k y).mapDerivedCategoryHomologyIso n).app _)
  rw [projPoint, Functor.map_comp]
  exact (congrArg (· ≫ _) (h.eq_of_tgt _ 0)).trans zero_comp

/-- The homology sheaves of `atBoth` are local systems on `X`. -/
theorem isLocalSystem_homology_atBoth (n : ℤ) :
    IsLocalSystem ((homologyFunctor (ModuleSheaf k X) n).obj (atBoth k N hx)) :=
  isLocalSystem_of_isOpen fun y => by
    have h {T : Set X} (hT : T ⊆ {x} ∨ T ⊆ {x}ᶜ) :=
      ((hasLocalSystemsOn_atPoint (k := k) (hx := hx) hT).biprod
        (hasLocalSystemsOn_atRest (N := N) (hx := hx) hT)) n
    by_cases hy : y = x
    · exact ⟨{x}, hx.2, hy, h (.inl le_rfl)⟩
    · exact ⟨{x}ᶜ, hx.1.isOpen_compl, hy, h (.inr le_rfl)⟩

/-- **Example** for `PerverseTStructure.IsStrictlyDecomposable`: the perverse sheaf `atBoth`. -/
theorem isStrictlyDecomposable_atBoth (hc : IsPreconnected ({x}ᶜ : Set X)) :
    (perverse₂ k N hx).IsStrictlyDecomposable (atBoth k N hx) :=
  isStrictlyDecomposable_ofIsFiniteClopen (isPreconnected_stratum (hx := hx) hc) fun _ n =>
    (isLocalSystem_homology_atBoth n).isLocalSystemOn _

/-- `atBoth` is a bounded complex. -/
theorem bounded_atBoth : TStructure.t.bounded (atBoth k N hx) := by
  have h (y : X) (j : ℤ) (h0 : j ≠ 0) (hN : j ≠ -(N : ℤ)) :
      IsZero ((stalkHomology k y j).obj (atBoth k N hx)) :=
    isZero_biprod _ (isZero_atPoint (.inr h0)) (isZero_atRest (.inr hN))
  exact ⟨⟨-N, (DerivedCategory.isGE_iff _ _).2 fun j hj => (isZero_iff_stalk _).2 fun y =>
      h y j (by lia) hj.ne⟩, ⟨0, (DerivedCategory.isLE_iff _ _).2 fun j hj =>
        (isZero_iff_stalk _).2 fun y => h y j hj.ne' (by lia)⟩⟩

end Complex

/-! ### Morphisms extend from the complement of a point -/

section Chain

variable {X : TopCat.{u}} (x : X)

/-- The family that consists of `∅`, `{x}` and `X`, as far as these sets are closed. All of them
have the dimension `0`. -/
def chainFamily : ClosedFamily X where
  sets :=
    { carrier := {a | a = ⊤ ∨ ∀ y ≠ x, y ∉ a}
      supClosed' := by
        rintro a (rfl | ha) b (rfl | hb)
        · exact .inl (top_sup_eq _)
        · exact .inl (top_sup_eq _)
        · exact .inl (sup_top_eq _)
        · exact .inr fun y hy h => h.elim (ha y hy) (hb y hy)
      infClosed' := by
        rintro a (rfl | ha) b hb
        · rwa [top_inf_eq]
        · exact .inr fun y hy h => ha y hy h.1 }
  bot_mem := .inr fun _ _ h => h
  dim _ := 0
  dim_sup _ _ := (max_self 0).symm

variable {x} (hx : IsClopen ({x} : Set X))

include hx in
/-- The sets of the family are open for an isolated point `x`. -/
theorem isFiniteClopen_chainFamily : (chainFamily x).IsFiniteClopen where
  finite := by
    refine Finite.of_injective (β := Prop × Prop)
      (fun a => (x ∈ (a : Closeds X), (a : Closeds X) = ⊤)) fun a b h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ha | ha := a.2
    · exact Subtype.ext (ha.trans (h2.mp ha).symm)
    · obtain hb | hb := b.2
      · exact Subtype.ext ((h2.mpr hb).trans hb.symm)
      · refine Subtype.ext (Closeds.ext (Set.ext fun y => ?_))
        obtain rfl | hy := eq_or_ne y x
        · exact iff_of_eq h1
        · exact iff_of_false (ha y hy) (hb y hy)
  isOpen a := by
    obtain ha | ha := a.2
    · rw [ha]
      exact isOpen_univ
    · by_cases h : x ∈ (a : Closeds X)
      · convert hx.2
        exact Set.ext fun y => ⟨fun hy => by_contra fun hyx => ha y hyx hy, fun hy => hy ▸ h⟩
      · convert isOpen_empty
        exact Set.eq_empty_of_forall_notMem fun y hy => by
          obtain rfl | hyx := eq_or_ne y x
          exacts [h hy, ha y hyx hy]
  top_mem := .inl rfl

/-- The set `{x}` of the family. -/
def chainPoint : (chainFamily x).sets := ⟨⟨{x}, hx.1⟩, .inr fun _ hy h => hy h⟩

/-- The set `X` of the family. -/
def chainTop (x : X) : (chainFamily x).sets := ⟨⊤, .inl rfl⟩

theorem chainPoint_lt_chainTop {y : X} (hy : y ≠ x) : chainPoint hx < chainTop x :=
  lt_of_le_of_ne (fun _ _ => trivial) fun h => hy <| by
    have h1 : y ∈ ((chainPoint hx : (chainFamily x).sets) : Closeds X) := by
      rw [h]
      trivial
    exact h1

theorem index_chainFamily {y : X} (hy : y ≠ x) :
    (isFiniteClopen_chainFamily hx).index y = chainTop x :=
  Subtype.ext (((isFiniteClopen_chainFamily hx).index y).2.resolve_right fun h =>
    h y hy ((isFiniteClopen_chainFamily hx).mem_index y))

variable (k : Type u) [Field k] [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]

/-- The perverse t-structure for the family `∅`, `{x}`, `X`. -/
noncomputable abbrev perverseChain : PerverseTStructure (chainFamily x)
    (𝟭 (DerivedCategory (ModuleSheaf k X))) := ofIsFiniteClopen (isFiniteClopen_chainFamily hx)

/-- The constant sheaf `k` as a perverse sheaf. -/
noncomputable def pervConst : (perverseChain hx k).Perv :=
  ⟨PerverseClopenExamples.constSheaf k X, (TStructure.mem_heart_iff _ _).2
    ⟨ofIsFiniteClopen_isLE_iff.2 fun y j hj => (stalk k y).map_isZero
      (isZero_homologyFunctor_singleFunctor_obj (ne_of_gt (by simpa [chainFamily] using hj)) _),
    ofIsFiniteClopen_isGE_iff.2 fun y j hj => (stalk k y).map_isZero
      (isZero_homologyFunctor_singleFunctor_obj (ne_of_lt (by simpa [chainFamily] using hj)) _)⟩⟩

/-- The constant sheaf on the complement of `x`, extended by zero. -/
noncomputable abbrev pervRest : (perverseChain hx k).Perv := partPerv (pervConst hx k) (chainTop x)

/-- **Example** for `PerverseTStructure.hasExtensions_ofIsFiniteClopen`: the perverse sheaf `P`, the
constant sheaf on the complement `U` of the isolated point `x`, extended by zero, has the strict
support `X`. The restriction of `P` to `U` is not zero, every endomorphism of this restriction is
the restriction of exactly one endomorphism of `P`, and every perverse sheaf with the strict support
`X` and with the same restriction is isomorphic to `P`. -/
theorem existsUnique_extension {y : X} (hy : y ≠ x) :
    let p := perverseChain hx k
    let P := pervRest hx k
    let U := restrictCompl k ((chainPoint hx : (chainFamily x).sets) : Closeds X)
    p.supports.HasStrictSupport P (chainTop x) ∧ ¬ IsZero (U.obj P.obj) ∧
      (∀ g : U.obj P.obj ⟶ U.obj P.obj, ∃! f : P ⟶ P, U.map (p.t.heart.ι.map f) = g) ∧
      ∀ Q : p.Perv, p.supports.HasStrictSupport Q (chainTop x) →
        Nonempty (U.obj Q.obj ≅ U.obj P.obj) → Nonempty (Q ≅ P) := by
  intro p P U
  have hP : p.supports.HasStrictSupport P (chainTop x) := hasStrictSupport_partPerv _ _
  have hb := chainPoint_lt_chainTop hx hy
  have hp : p.HasExtensions := hasExtensions_ofIsFiniteClopen _
  refine ⟨hP, fun h => ?_, fun g => ?_, fun Q hQ ⟨e⟩ => hp.nonempty_iso hb hQ hP e⟩
  · refine PerverseClopenExamples.not_isZero_stalk_homology_constSheaf (k := k) y
      ((isZero_stalkHomology_restrictClosed_iff (mem_part.2 (index_chainFamily hx hy)) _ 0).1 ?_)
    exact (isZero_restrictCompl_iff _ _).1 h 0 y hy
  · obtain ⟨f, hf⟩ := hp hb hP hP g
    refine ⟨f, hf, fun f' hf' => sub_eq_zero.1 (eq_zero_of_restrictCompl_map_eq_zero hb hP ?_)⟩
    exact U.map_sub.trans (sub_eq_zero.2 (hf'.trans hf.symm))

end Chain

end PerverseTwoSupportsExamples
