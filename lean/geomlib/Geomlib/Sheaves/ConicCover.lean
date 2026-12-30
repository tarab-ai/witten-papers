/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ExactFunctorDerived
import Geomlib.Sheaves.NerveComparison
import Geomlib.Sheaves.TopologicalCone
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Coverings of a space by cones

Let the space `X` be the union of finitely many sets `A_a`, for `a ∈ V`. The nerve is the set of the
nonempty `I ⊆ V` such that `A_I = ⋂ a ∈ I, A_a` is not empty. The covering is *conic* if every `A_I`
is a cone, and if the points of `A_I` that lie in a further set `A_a` form the union of the base of
this cone and of a closed set `L_I`, the wall, that consists of rays.

For the proofs only the following is important: the `A_I` are closed subsets of `X`, indexed by a
partially ordered set `N`, and for every point `x` there is a greatest `I` with `x ∈ A_I`, called
the index of `x`. So we take this as the definition. `ConicCover.ofFamily` is the case of a nerve,
with `index x = {a | x ∈ A_a}`. There the sets `A_a` need not be closed; the `A_I` are closed, as
cones. If `L_I` is not empty, then it contains the vertex; this is a consequence, not a condition.

## Main definitions

* `ConicCover N X`: a covering by cones, indexed by the partially ordered set `N`.
* `ConicCover.nerve A`, `ConicCover.ofFamily`: the nerve of a family of sets, and the conic covering
  given by a family of sets.
* `ConicCover.restriction k`: the functor `𝒮` from sheaves to diagrams of sheaves, with
  `(𝒮 F)(J) = F^{A_J}`, and `ConicCover.toRestriction k`, the maps `F ⟶ (𝒮 F)(J)`.
* `ConicCover.isConic k`: the sheaves that are conic for all cones of the covering, and
  `ConicCover.isConicComplex k`: the bounded complexes whose homology sheaves have this property.
* `ConicCover.Model F`: a complex of diagrams `M` of `k`-modules with a morphism `ε` from the
  constant sheaves `M(J)` to `F^{A_J}` that is an isomorphism on the stalks at the vertices.
* `ConicCover.stratum k I`: the functor that maps `F` to its part on `A_I \ ∂A_I`, extended by zero.

## Main results

* `ConicCover.prop_of_stratum`: a triangulated subcategory of the derived category that contains the
  parts of `F` on the sets `A_I \ ∂A_I` contains `F`.
* `ConicCover.isCoinducedFrom_stratum`: the diagram of the restrictions of such a part is coinduced
  from `I`.
* `ConicCover.bijectiveOnHomsTo_derivedConstToValue_app`: a complex `E` with support in `A_J` does
  not distinguish `F` and `F^{A_J}`.
* `ConicCover.Model.stalkIso`: the value of a model of `F` at `J` is the stalk of `F` at `p_J`.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology

universe w₁ w₂ w₃ w₄ v u

/-- **A covering of the space `X` by cones `A_I`**, indexed by a partially ordered set `N`. For
every `x` there is a greatest `I` such that `x ∈ A_I`; it is the index of `x`. The set `∂A_I` of the
points of `A_I` that lie in some `A_J` with `J > I` is the union of the base of the cone `A_I` and
of a closed set `L_I`, the wall. The wall is a union of rays of `A_I`; it may be empty.

Usually `N` is the nerve of a finite family of sets, see `ConicCover.ofFamily`; the definition does
not need this. If the wall is not empty, then it contains the vertex. This is not a condition: it
follows by `TopologicalCone.IsUnionOfRays.vertex_mem`. The space `X` need not be a Hausdorff space,
and the sets `A_I` need not be compact. -/
structure ConicCover (N : Type v) [PartialOrder N] (X : TopCat.{u}) where
  /-- The greatest `I` such that `x ∈ A_I`. -/
  index : X → N
  /-- The set `A_I` as a cone. -/
  cone : N → TopologicalCone X
  mem_carrier_cone_iff : ∀ I x, x ∈ (cone I).carrier ↔ I ≤ index x
  /-- The set `L_I`. -/
  wall : N → Closeds X
  /-- `∂A_I` is the union of the base and the wall. -/
  mem_base_or_mem_wall_iff : ∀ I x, x ∈ (cone I).base ∨ x ∈ wall I ↔ I < index x
  isUnionOfRays_wall : ∀ I, (cone I).IsUnionOfRays (wall I)

/-! ### Restriction to a closed subset, and morphisms in the derived category -/

namespace ModuleSheaf

variable {k : Type u} [Ring k] {X : TopCat.{u}}

/-- If a map of sheaves is a monomorphism on the stalks outside `S`, then its kernel is zero outside
`S`. -/
theorem supportedOn_kernel {S : Set X} {F G : ModuleSheaf k X} (φ : F ⟶ G)
    (h : ∀ x ∉ S, Mono ((stalk k x).map φ)) : supportedOn k S (kernel φ) := by
  intro x hx
  have h1 := h x hx
  refine IsZero.of_mono_eq_zero ((stalk k x).map (kernel.ι φ)) ?_
  rw [← cancel_mono ((stalk k x).map φ), ← Functor.map_comp, kernel.condition, Functor.map_zero,
    zero_comp]

/-- If a map of sheaves is an epimorphism on the stalks outside `S`, then its cokernel is zero
outside `S`. -/
theorem supportedOn_cokernel {S : Set X} {F G : ModuleSheaf k X} (φ : F ⟶ G)
    (h : ∀ x ∉ S, Epi ((stalk k x).map φ)) : supportedOn k S (cokernel φ) := by
  intro x hx
  have h1 := h x hx
  refine IsZero.of_epi_eq_zero ((stalk k x).map (cokernel.π φ)) ?_
  rw [← cancel_epi ((stalk k x).map φ), ← Functor.map_comp, cokernel.condition, Functor.map_zero,
    comp_zero]

section Const

variable [HasDerivedCategory.{w₁} (ModuleSheaf k X)] [HasDerivedCategory.{w₂} (ModuleCat.{u} k)]

/-- The stalk at `x` of the constant sheaf given by a complex `M` of `k`-modules is `M`. -/
noncomputable def derivedConstStalkIso (x : X) : 𝟭 (DerivedCategory (ModuleCat.{u} k)) ≅
    (const k X).mapDerivedCategory ⋙ (stalk k x).mapDerivedCategory :=
  (Functor.mapDerivedCategoryIdIso (ModuleCat.{u} k)).symm ≪≫
    NatIso.mapDerivedCategory (constStalkIso k x).symm ≪≫
    (Functor.mapDerivedCategoryCompIso (const k X) (stalk k x)).symm

instance (x : X) : NatTrans.CommShift (derivedConstStalkIso (k := k) x).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift ((Functor.mapDerivedCategoryIdIso (ModuleCat.{u} k)).inv ≫
    (constStalkIso k x).inv.mapDerivedCategory ≫
    (Functor.mapDerivedCategoryCompIso (const k X) (stalk k x)).inv) ℤ)

end Const

variable [HasDerivedCategory.{w₁} (ModuleSheaf k X)]

/-- Let `Z` be a closed subset of `X`, and let `E` be a bounded complex whose homology sheaves are
zero outside `Z`. Then the composition with `F ⟶ F^Z` is a bijection from `Hom (F^Z, E⟦n⟧)` to
`Hom (F, E⟦n⟧)` for all `n : ℤ` and all bounded complexes `F`. -/
theorem bijectiveOnHomsTo_toRestrictClosed (Z : Closeds X) {F E : DerivedCategory (ModuleSheaf k X)}
    (hF : DerivedCategory.TStructure.t.bounded F) (hE : DerivedCategory.TStructure.t.bounded E)
    (h : ∀ j, supportedOn k (Z : Set X)
      ((DerivedCategory.homologyFunctor (ModuleSheaf k X) j).obj E)) :
    bijectiveOnHomsTo E ((toRestrictClosed k Z).mapDerivedCategory.app F) := by
  have h1 (x : X) (hx : x ∉ (Z : Set X)ᶜ) (G : ModuleSheaf k X) :
      IsIso ((stalk k x).map ((toRestrictClosed k Z).app G)) :=
    isIso_stalk_toRestrictClosed Z G (not_not.1 hx)
  exact NatTrans.bijectiveOnHomsTo_mapDerivedCategory_app _ hF hE
    (fun i j m a => ext_eq_zero_of_supportedOn Z.isClosed
      (supportedOn_kernel _ fun x hx => @IsIso.mono_of_iso _ _ _ _ _ (h1 x hx _)) (h j) a)
    (fun i j m a => ext_eq_zero_of_supportedOn Z.isClosed
      (supportedOn_cokernel _ fun x hx => @IsIso.epi_of_iso _ _ _ _ _ (h1 x hx _)) (h j) a)

end ModuleSheaf

instance {k : Type u} [Ring k] {X : TopCat.{u}} (A : TopologicalCone X) :
    (A.conicOn k).IsClosedUnderIsomorphisms :=
  inferInstanceAs (A.isConic k ⊓ ModuleSheaf.supportedOn k _).IsClosedUnderIsomorphisms

namespace ConicCover

/-! ### The covering given by a family of sets -/

section Family

variable {V : Type v} {X : TopCat.{u}} (A : V → Set X)

/-- The nerve of a family of sets: the finite nonempty `I ⊆ V` such that the `A_a`, `a ∈ I`, have a
common point. -/
def nerve : PreAbstractSimplicialComplex V where
  faces := {I | I.Nonempty ∧ ∃ x, ∀ a ∈ I, x ∈ A a}
  isRelLowerSet_faces _ hI := ⟨hI.1, fun _ hJ hJ' =>
    ⟨hJ', hI.2.imp fun _ hx a ha => hx a (hJ ha)⟩⟩

/-- **The conic covering given by a finite family of sets** `A_a` with the union `X`. For every `I`
in the nerve one needs a cone with the underlying set `A_I = ⋂ a ∈ I, A_a`, and a closed set `L_I`,
a union of rays, such that the base and `L_I` together are the set of the points of `A_I` that lie
in some `A_a` with `a ∉ I`. That the sets `A_a` are closed is a consequence. -/
noncomputable def ofFamily [Finite V] (hA : ∀ x, ∃ a, x ∈ A a)
    (cone : (nerve A).faces → TopologicalCone X)
    (mem_carrier : ∀ I x, x ∈ (cone I).carrier ↔ ∀ a ∈ I.1, x ∈ A a)
    (wall : (nerve A).faces → Closeds X)
    (mem_boundary : ∀ I x, x ∈ (cone I).base ∨ x ∈ wall I ↔
      (∀ a ∈ I.1, x ∈ A a) ∧ ∃ a ∉ I.1, x ∈ A a)
    (isUnionOfRays_wall : ∀ I, (cone I).IsUnionOfRays (wall I)) :
    ConicCover (nerve A).faces X where
  index x := ⟨(Set.toFinite {a | x ∈ A a}).toFinset,
    (hA x).imp fun _ ha => (Set.toFinite {a | x ∈ A a}).mem_toFinset.2 ha, x,
    fun _ ha => (Set.toFinite {a | x ∈ A a}).mem_toFinset.1 ha⟩
  cone := cone
  mem_carrier_cone_iff I x := (mem_carrier I x).trans
    ⟨fun h a ha => (Set.toFinite {a | x ∈ A a}).mem_toFinset.2 (h a ha),
      fun h a ha => (Set.toFinite {a | x ∈ A a}).mem_toFinset.1 (h ha)⟩
  wall := wall
  mem_base_or_mem_wall_iff I x := by
    refine (mem_boundary I x).trans ?_
    rw [← Subtype.coe_lt_coe]
    refine (and_congr (forall₂_congr fun a _ => ?_) ?_).trans Finset.ssubset_def.symm
    · exact (Set.toFinite {a | x ∈ A a}).mem_toFinset.symm
    · rw [Finset.not_subset]
      exact exists_congr fun a => and_comm.trans
        (and_congr_left fun _ => (Set.toFinite {a | x ∈ A a}).mem_toFinset.symm)
  isUnionOfRays_wall := isUnionOfRays_wall

end Family

/-! ### The sets of the covering -/

variable {N : Type v} [PartialOrder N] {X : TopCat.{u}} (C : ConicCover N X)

/-- The same covering with an isomorphic index set. -/
def reindex {N' : Type*} [PartialOrder N'] (e : N ≃o N') : ConicCover N' X where
  index x := e (C.index x)
  cone I := C.cone (e.symm I)
  mem_carrier_cone_iff _ x := (C.mem_carrier_cone_iff _ x).trans e.symm_apply_le
  wall I := C.wall (e.symm I)
  mem_base_or_mem_wall_iff _ x := (C.mem_base_or_mem_wall_iff _ x).trans e.symm_apply_lt
  isUnionOfRays_wall I := C.isUnionOfRays_wall (e.symm I)

/-- The set `∂A_I` of the points of `A_I` that lie in some `A_J` with `J > I`. -/
def boundary (I : N) : Closeds X where
  carrier := C.index ⁻¹' Set.Ioi I
  isClosed' := by
    convert (C.cone I).isClosed_base.union (C.wall I).isClosed using 1
    ext x
    exact (C.mem_base_or_mem_wall_iff I x).symm

theorem mem_boundary_iff {I : N} {x : X} : x ∈ C.boundary I ↔ I < C.index x := Iff.rfl

theorem boundary_le (I : N) : C.boundary I ≤ (C.cone I).carrier := fun x hx =>
  (C.mem_carrier_cone_iff I x).2 (le_of_lt (C.mem_boundary_iff.1 hx))

theorem carrier_le {I J : N} (h : I ≤ J) : (C.cone J).carrier ≤ (C.cone I).carrier := fun x hx =>
  (C.mem_carrier_cone_iff I x).2 (h.trans ((C.mem_carrier_cone_iff J x).1 hx))

/-- The set `A_I \ ∂A_I` consists of the points with the index `I`. -/
theorem coe_carrier_sdiff_boundary (I : N) :
    ((C.cone I).carrier : Set X) \ C.boundary I = C.index ⁻¹' {I} := by
  ext x
  refine ⟨fun h => ?_, fun h => ⟨?_, fun h' => ?_⟩⟩
  · have h1 := (C.mem_carrier_cone_iff I x).1 h.1
    exact (h1.eq_of_not_lt h.2).symm
  · exact (C.mem_carrier_cone_iff I x).2 (Set.mem_singleton_iff.1 h).ge
  · exact (C.mem_boundary_iff.1 h').ne' h

/-! ### Diagrams of sheaves -/

variable (k : Type u) [Ring k]

/-- The diagram `J ↦ F^{A_J}` of the restrictions of a sheaf `F` to the sets of the covering,
extended by zero. -/
noncomputable def restriction : ModuleSheaf k X ⥤ N ⥤ ModuleSheaf k X :=
  Functor.flip
    { obj J := ModuleSheaf.restrictClosed k (C.cone J).carrier
      map h := ModuleSheaf.restrictClosedMap k (C.carrier_le (leOfHom h))
      map_id _ := ModuleSheaf.restrictClosedMap_refl _
      map_comp _ _ := (ModuleSheaf.restrictClosedMap_comp _ _).symm }

/-- The maps `F ⟶ F^{A_J}`, as a morphism of diagrams. -/
noncomputable def toRestriction : Functor.const N ⟶ C.restriction k where
  app F :=
    { app J := (ModuleSheaf.toRestrictClosed k (C.cone J).carrier).app F
      naturality _ _ h := (Category.id_comp _).trans
        (ModuleSheaf.toRestrictClosed_restrictClosedMap (C.carrier_le (leOfHom h)) F).symm }
  naturality _ _ φ := NatTrans.ext <| funext fun J =>
    (ModuleSheaf.toRestrictClosed k (C.cone J).carrier).naturality φ

instance : PreservesFiniteLimits (C.restriction k) where
  preservesFiniteLimits K _ _ := preservesLimitsOfShape_of_evaluation _ K fun J =>
    inferInstanceAs (PreservesLimitsOfShape K (ModuleSheaf.restrictClosed k (C.cone J).carrier))

instance : PreservesFiniteColimits (C.restriction k) where
  preservesFiniteColimits K _ _ := preservesColimitsOfShape_of_evaluation _ K fun J =>
    inferInstanceAs (PreservesColimitsOfShape K (ModuleSheaf.restrictClosed k (C.cone J).carrier))

instance : (C.restriction k).Additive where
  map_add := NatTrans.ext <| funext fun J =>
    (ModuleSheaf.restrictClosed k (C.cone J).carrier).map_add

instance {R : Type u} [CommRing R] : (C.restriction R).Linear R where
  map_smul f r := NatTrans.ext <| funext fun J =>
    Functor.map_smul (ModuleSheaf.restrictClosed R (C.cone J).carrier) r f

/-! ### The filtration by the strata -/

/-- The part `F_I` of `F` on `A_I \ ∂A_I`, extended by zero. -/
noncomputable abbrev stratum (I : N) : ModuleSheaf k X ⥤ ModuleSheaf k X :=
  ModuleSheaf.restrictDiff k (C.boundary_le I)

/-- The union of the sets `A_I` with `I ∈ U`. -/
def union [Finite N] {U : Set N} (hU : IsUpperSet U) : Closeds X where
  carrier := C.index ⁻¹' U
  isClosed' := by
    have h : C.index ⁻¹' U = ⋃ I ∈ U, (C.cone I).carrier := by
      ext x
      simp only [Set.mem_iUnion, SetLike.mem_coe, C.mem_carrier_cone_iff, exists_prop]
      exact ⟨fun h => ⟨_, h, le_rfl⟩, fun ⟨I, hI, h⟩ => hU h hI⟩
    rw [h]
    exact U.toFinite.isClosed_biUnion fun I _ => (C.cone I).carrier.isClosed

/-- **The filtration by the strata.** Let `P` be a triangulated subcategory of the derived category
of sheaves, closed under isomorphisms. If `P` contains the parts `F_I` of a complex `F` on the sets
`A_I \ ∂A_I`, for all `I`, then `P` contains `F`. The complex need not be bounded. -/
theorem prop_of_stratum [Finite N] [HasDerivedCategory.{w₁} (ModuleSheaf k X)]
    (P : ObjectProperty (DerivedCategory (ModuleSheaf k X))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {F : DerivedCategory (ModuleSheaf k X)}
    (h : ∀ I, P ((C.stratum k I).mapDerivedCategory.obj F)) : P F := by
  have key (n : ℕ) : ∀ (U : Set N) (hU : IsUpperSet U), U.ncard = n →
      P ((ModuleSheaf.restrictClosed k (C.union hU)).mapDerivedCategory.obj F) := by
    induction n with
    | zero =>
      intro U hU hn
      obtain rfl := (Set.ncard_eq_zero).1 hn
      let e : DerivedCategory.Q.obj _ ≅ F := DerivedCategory.Q.objObjPreimageIso F
      refine P.prop_of_isZero (IsZero.of_iso ?_
        ((ModuleSheaf.restrictClosed k (C.union hU)).mapDerivedCategory.mapIso e.symm))
      refine Functor.isZero_mapDerivedCategory_obj_Q_obj _ _ fun i => ?_
      exact (ModuleSheaf.isZero_iff_stalk _).2 fun x =>
        ModuleSheaf.supportedOn_restrictClosed (C.union hU) _ x fun hx => hx
    | succ n ih =>
      intro U hU hn
      have hne : U.Nonempty := (Set.ncard_pos).1 (hn ▸ n.succ_pos)
      obtain ⟨I, hI⟩ := U.toFinite.exists_minimal hne
      have hU' : IsUpperSet (U \ {I}) := fun J J' hJ hJU =>
        ⟨hU hJ hJU.1, fun h' => hJU.2 (le_antisymm (hJ.trans_eq h')
          (hI.2 hJU.1 (hJ.trans_eq h')))⟩
      have hle : C.union hU' ≤ C.union hU := fun x hx => hx.1
      have hd : (C.union hU : Set X) \ C.union hU' =
          ((C.cone I).carrier : Set X) \ C.boundary I := by
        rw [C.coe_carrier_sdiff_boundary]
        ext x
        change C.index x ∈ U ∧ ¬ (C.index x ∈ U ∧ C.index x ≠ I) ↔ C.index x = I
        exact ⟨fun hx => not_not.1 fun hxI => hx.2 ⟨hx.1, hxI⟩,
          fun hx => ⟨hx ▸ hI.1, fun h' => h'.2 hx⟩⟩
      have h1 := ModuleSheaf.isIso_restrictDiffMap (k := k) hle (C.boundary_le I)
        (fun x hx => hU ((C.mem_carrier_cone_iff I x).1 hx) hI.1)
        (fun x hx => ⟨hU (le_of_lt hx) hI.1, ne_of_gt hx⟩) hd
      let e := NatIso.mapDerivedCategory (asIso (ModuleSheaf.restrictDiffMap k hle (C.boundary_le I)
        (fun x hx => hU ((C.mem_carrier_cone_iff I x).1 hx) hI.1)
        (fun x hx => ⟨hU (le_of_lt hx) hI.1, ne_of_gt hx⟩)))
      obtain ⟨δ, hT⟩ := NatTrans.exists_mapDerivedCategory_distTriang
        (ModuleSheaf.restrictDiffι k hle) (ModuleSheaf.restrictClosedMap k hle)
        (ModuleSheaf.restrictDiffι_comp_restrictClosedMap hle)
        (ModuleSheaf.shortExact_restrictDiffSequence hle) F
      refine P.ext_of_isTriangulatedClosed₂ _ hT (P.prop_of_iso (e.app F).symm (h I)) (ih _ hU' ?_)
      rw [Set.ncard_sdiff_singleton_of_mem hI.1, hn, Nat.add_sub_cancel]
  have h1 : IsIso (ModuleSheaf.toRestrictClosed k (C.union isUpperSet_univ)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun G => ModuleSheaf.isIso_toRestrictClosed_app
      fun x hx => (hx (Set.mem_univ (C.index x))).elim
  let e := NatIso.mapDerivedCategory
    (asIso (ModuleSheaf.toRestrictClosed k (C.union isUpperSet_univ)))
  exact P.prop_of_iso ((e.symm.app F) ≪≫ (Functor.mapDerivedCategoryIdIso _).app F)
    (key _ Set.univ isUpperSet_univ rfl)

/-- The diagram of the restrictions of `F_I` to the sets of the covering is coinduced from `I`:
the restriction to `A_J` is `F_I` for `J ≤ I`, and zero for the other `J`. -/
theorem isCoinducedFrom_stratum (I : N) (F : ModuleSheaf k X) :
    IsCoinducedFrom (C.toRestriction k) I ((C.stratum k I).obj F) := by
  have h := ModuleSheaf.supportedOn_restrictDiff (C.boundary_le I) F
  rw [C.coe_carrier_sdiff_boundary] at h
  refine ⟨fun J hJ => ModuleSheaf.isIso_toRestrictClosed_app (ModuleSheaf.supportedOn_mono ?_ _ h),
    fun J hJ => (ModuleSheaf.isZero_iff_stalk _).2 fun x => ?_⟩
  · exact fun x hx => (C.mem_carrier_cone_iff J x).2 (hJ.trans_eq (Set.mem_singleton_iff.1 hx).symm)
  · by_cases hx : x ∈ (C.cone J).carrier
    · have h1 := ModuleSheaf.isIso_stalk_toRestrictClosed _ ((C.stratum k I).obj F) hx
      refine (h x fun hx' => hJ ?_).of_iso (asIso ((ModuleSheaf.stalk k x).map
        ((ModuleSheaf.toRestrictClosed k (C.cone J).carrier).app ((C.stratum k I).obj F)))).symm
      exact ((C.mem_carrier_cone_iff J x).1 hx).trans_eq (Set.mem_singleton_iff.1 hx')
    · exact ModuleSheaf.supportedOn_restrictClosed _ _ x hx

/-! ### The restriction maps in the derived category -/

section Restriction

variable {k} [HasDerivedCategory.{w₁} (ModuleSheaf k X)]
  [HasDerivedCategory.{w₂} (N ⥤ ModuleSheaf k X)]

/-- The value of `derivedConstToValue` for a covering is given by the maps `F ⟶ F^{A_J}`. -/
private theorem derivedConstToValue_app (J : N) (F : DerivedCategory (ModuleSheaf k X)) :
    (derivedConstToValue (C.toRestriction k) J).app F =
      (Functor.mapDerivedCategoryIdIso (ModuleSheaf k X)).inv.app F ≫
      (constToValue (C.toRestriction k) J).mapDerivedCategory.app F ≫
      (Functor.mapDerivedCategoryCompIso (C.restriction k)
        ((evaluation N (ModuleSheaf k X)).obj J)).inv.app F := rfl

/-- On the stalks at the points of `A_J` the map `F ⟶ F^{A_J}` is an isomorphism, for all complexes
`F`. -/
theorem isIso_stalk_derivedConstToValue_app [HasDerivedCategory.{w₃} (ModuleCat.{u} k)] {J : N}
    {x : X} (hx : x ∈ (C.cone J).carrier) (F : DerivedCategory (ModuleSheaf k X)) :
    IsIso ((ModuleSheaf.stalk k x).mapDerivedCategory.map
      ((derivedConstToValue (C.toRestriction k) J).app F)) := by
  have h := NatTrans.isIso_map_mapDerivedCategory_app (ModuleSheaf.stalk k x)
    (constToValue (C.toRestriction k) J) F fun n =>
      ModuleSheaf.isIso_stalk_toRestrictClosed (C.cone J).carrier _ hx
  rw [derivedConstToValue_app, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Let the homology sheaves of `E` be zero outside `A_J`. Then the composition with `F ⟶ F^{A_J}`
is a bijection from `Hom (F^{A_J}, E⟦n⟧)` to `Hom (F, E⟦n⟧)` for all `n`. -/
theorem bijectiveOnHomsTo_derivedConstToValue_app {J : N} {F E : DerivedCategory (ModuleSheaf k X)}
    (hF : DerivedCategory.TStructure.t.bounded F) (hE : DerivedCategory.TStructure.t.bounded E)
    (h : ∀ j, ModuleSheaf.supportedOn k ((C.cone J).carrier : Set X)
      ((DerivedCategory.homologyFunctor _ j).obj E)) :
    bijectiveOnHomsTo E ((derivedConstToValue (C.toRestriction k) J).app F) := by
  rw [derivedConstToValue_app]
  refine (bijectiveOnHomsTo E).comp_mem _ _ (bijectiveOnHomsTo_of_isIso E _)
    ((bijectiveOnHomsTo E).comp_mem _ _ ?_ (bijectiveOnHomsTo_of_isIso E _))
  exact ModuleSheaf.bijectiveOnHomsTo_toRestrictClosed (C.cone J).carrier hF hE h

end Restriction

/-! ### Conic complexes and their models -/

/-- The sheaves that are conic for all cones of the covering. -/
def isConic : ObjectProperty (ModuleSheaf k X) := fun F => ∀ I, (C.cone I).isConic k F

instance : (C.isConic k).IsClosedUnderIsomorphisms where
  of_iso e h I := ((C.cone I).isConic k).prop_of_iso e (h I)

instance : (C.isConic k).ContainsZero where
  exists_zero := ⟨_, (ModuleSheaf.const k X).map_isZero (isZero_zero _),
    fun I => (C.cone I).isConic_const _⟩

variable [HasDerivedCategory.{w₁} (ModuleSheaf k X)]

/-- The bounded complexes of sheaves such that all homology sheaves are conic for all cones of the
covering. -/
def isConicComplex : ObjectProperty (DerivedCategory (ModuleSheaf k X)) := fun F =>
  DerivedCategory.TStructure.t.bounded F ∧
    ∀ n, C.isConic k ((DerivedCategory.homologyFunctor (ModuleSheaf k X) n).obj F)

variable [HasDerivedCategory.{w₂} (N ⥤ ModuleSheaf k X)] [HasDerivedCategory.{w₃} (ModuleCat.{u} k)]
  [HasDerivedCategory.{w₄} (N ⥤ ModuleCat.{u} k)] {k}

/-- **A model of a complex of sheaves** `F` for the covering `C`: a complex `M` of diagrams of
`k`-modules, and a morphism `ε` from the diagram of the constant sheaves `M(J)` to the diagram of
the restrictions `F^{A_J}`, in the derived category. For every `J` it must be an isomorphism on the
stalks at the vertex `p_J`. Then `M(J)` is isomorphic to the stalk of `F` at `p_J`. -/
structure Model (F : DerivedCategory (ModuleSheaf k X)) where
  /-- The complex of diagrams `M`. -/
  diagram : DerivedCategory (N ⥤ ModuleCat.{u} k)
  /-- The morphism `ε`. -/
  hom : ((ModuleSheaf.const k X).onDiagrams N).mapDerivedCategory.obj diagram ⟶
    (C.restriction k).mapDerivedCategory.obj F
  isIso_stalk : ∀ J, IsIso ((ModuleSheaf.stalk k (C.cone J).vertex).mapDerivedCategory.map
    (derivedValueMap hom J))

variable {C} in
/-- **The values of a model** `M` of `F` are the stalks of `F` at the vertices: `M(J) ≅ F_{p_J}`. -/
noncomputable def Model.stalkIso {F : DerivedCategory (ModuleSheaf k X)} (M : C.Model F) (J : N) :
    (derivedEvaluation (ModuleCat.{u} k) J).obj M.diagram ≅
      (ModuleSheaf.stalk k (C.cone J).vertex).mapDerivedCategory.obj F :=
  have := M.isIso_stalk J
  have := C.isIso_stalk_derivedConstToValue_app (C.cone J).vertex_mem F
  (ModuleSheaf.derivedConstStalkIso (C.cone J).vertex).app _ ≪≫
    asIso ((ModuleSheaf.stalk k (C.cone J).vertex).mapDerivedCategory.map
      (derivedValueMap M.hom J)) ≪≫
    (asIso ((ModuleSheaf.stalk k (C.cone J).vertex).mapDerivedCategory.map
      ((derivedConstToValue (C.toRestriction k) J).app F))).symm

end ConicCover
