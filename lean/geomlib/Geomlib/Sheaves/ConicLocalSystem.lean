/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicComparison
import Geomlib.Sheaves.OpenRestriction

/-!
# The locally constant sheaf that is given by a diagram of isomorphisms

Let `C` be a conic covering of `X` with a finite index set `N`, and let `D` be a diagram of
`k`-modules on `N` whose maps are isomorphisms. We glue the constant sheaves `D(J)` on the sets
`A_J`. The result is a locally constant sheaf `F` on `X`. It is conic for the covering, its
restrictions to the sets are `F^{A_J} ≅ D(J)^{A_J}`, and `D` is a model of `F`. So the groups
`Ext F F' n` for two such sheaves, and the cohomology of `F`, can be computed with the diagrams.

## Main definitions

* `ConicCover.localSystem C D`: the sheaf `F`, the limit of the sheaves `D(J)^{A_J}`.
* `ConicCover.restrictionLocalSystemIso`: the isomorphisms `F^{A_J} ≅ D(J)^{A_J}`.
* `ConicCover.SheafModel.ofLocalSystem`: the model `D` of this sheaf.

## Main results

* `CategoryTheory.Limits.IsLimit.isIso_π_app_of_le`: the limit of a diagram on a partially ordered
  set that is zero outside the set of the `J ≤ i` and consists of isomorphisms there.
* `ConicCover.nonempty_stalk_localSystem_iso`: the stalks of `F`.
* `ConicCover.exists_pullback_localSystem_iso`: the sheaf `F` is locally constant.
* `ConicCover.isConic_localSystem`: the sheaf `F` is conic for the covering.
-/

open CategoryTheory Limits TopologicalSpace

universe w v u

/-- Let `G` be a diagram on a partially ordered set such that `G(J) = 0` for all `J` that are not
`≤ i`, and `G(J) ⟶ G(J')` is an isomorphism for all `J ≤ J' ≤ i`. Then the limit of `G` is `G(J)`,
for every `J ≤ i`. -/
theorem CategoryTheory.Limits.IsLimit.isIso_π_app_of_le {N : Type v} [PartialOrder N]
    {A : Type u} [Category.{w} A] [HasZeroMorphisms A] {G : N ⥤ A} {c : Cone G} (hc : IsLimit c)
    (i : N) (hz : ∀ J, ¬ J ≤ i → IsZero (G.obj J))
    (hG : ∀ J J' (h : J ≤ J'), J' ≤ i → IsIso (G.map (homOfLE h))) {J : N} (hJ : J ≤ i) :
    IsIso (c.π.app J) := by
  classical
  have h1 (J : N) (h : J ≤ i) : c.π.app J ≫ G.map (homOfLE h) = c.π.app i := c.w _
  have hi (J : N) (h : J ≤ i) := hG J i h le_rfl
  suffices hπ : IsIso (c.π.app i) by
    have := hi J hJ
    exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ this hπ (h1 J hJ)
  let c' : Cone G :=
    { pt := G.obj i
      π :=
        { app J := if h : J ≤ i then @inv _ _ _ _ (G.map (homOfLE h)) (hi J h) else 0
          naturality J J' f := by
            by_cases h' : J' ≤ i
            · have h : J ≤ i := (leOfHom f).trans h'
              have := hi J h
              have := hi J' h'
              simp only [dite_eq_left h, dite_eq_left h', Functor.const_obj_obj,
                Functor.const_obj_map, Category.id_comp]
              rw [IsIso.eq_inv_comp, IsIso.comp_inv_eq, ← G.map_comp]
              rfl
            · exact (hz J' h').eq_of_tgt _ _ } }
  refine ⟨hc.lift c', hc.hom_ext fun J => ?_, ?_⟩
  · rw [Category.assoc, hc.fac, Category.id_comp]
    by_cases h : J ≤ i
    · have := hi J h
      simp only [c', dite_eq_left h]
      rw [IsIso.comp_inv_eq, h1]
    · exact (hz J h).eq_of_tgt _ _
  · rw [hc.fac]
    have := hi i le_rfl
    simp only [c', dite_eq_left le_rfl]
    exact IsIso.inv_eq_of_hom_inv_id ((Category.comp_id _).trans (G.map_id i))

namespace ConicCover

open ModuleSheaf

variable {N : Type v} [PartialOrder N] {X : TopCat.{u}} (C : ConicCover N X)
  {k : Type u} [CommRing k] (D : N ⥤ ModuleCat.{u} k)

/-- The diagram `J ↦ D(J)^{A_J}`, where `D(J)` stands for the constant sheaf. -/
noncomputable def pieces : N ⥤ ModuleSheaf k X where
  obj J := (restrictClosed k (C.cone J).carrier).obj ((const k X).obj (D.obj J))
  map {_ J'} h := (restrictClosedMap k (C.carrier_le (leOfHom h))).app _ ≫
    (restrictClosed k (C.cone J').carrier).map ((const k X).map (D.map h))
  map_id := (Functor.prod' (𝟭 N) (D ⋙ const k X) ⋙
    Functor.uncurry.obj (C.restriction k).flip).map_id
  map_comp := (Functor.prod' (𝟭 N) (D ⋙ const k X) ⋙
    Functor.uncurry.obj (C.restriction k).flip).map_comp

/-- The maps `D(J) ⟶ D(J)^{A_J}`, as a morphism of diagrams. -/
noncomputable def toPieces : ((const k X).onDiagrams N).obj D ⟶ C.pieces D where
  app J := (toRestrictClosed k (C.cone J).carrier).app ((const k X).obj (D.obj J))
  naturality J J' h := by
    have h1 := toRestrictClosed_restrictClosedMap_assoc (C.carrier_le (leOfHom h))
      ((const k X).obj (D.obj J)) ((restrictClosed k (C.cone J').carrier).map
        ((const k X).map (D.map h)))
    exact (toRestrictClosed_naturality (C.cone J').carrier ((const k X).map (D.map h))).symm.trans
      h1.symm

variable [Finite N]

instance hasLimitsOfShape_moduleSheaf : HasLimitsOfShape N (ModuleSheaf k X) :=
  have := Fintype.ofFinite N
  hasLimitsOfShape_of_hasFiniteLimits _ _

/-- **The sheaf given by a diagram** `D`: the limit of the sheaves `D(J)^{A_J}`. If the maps of `D`
are isomorphisms, then it is conic and `D` is a model of it, see `ConicCover.isConic_localSystem`
and `ConicCover.SheafModel.ofLocalSystem`. -/
noncomputable def localSystem : ModuleSheaf k X := limit (C.pieces D)

variable {D} (hD : ∀ ⦃J J' : N⦄ (h : J ⟶ J'), IsIso (D.map h))
include hD

/-- The stalk of the projection to `D(J)^{A_J}` is an isomorphism at the points of `A_J`. -/
theorem isIso_stalk_π (J : N) {x : X} (hx : x ∈ (C.cone J).carrier) :
    IsIso ((stalk k x).map (limit.π (C.pieces D) J)) := by
  have := Fintype.ofFinite N
  refine (isLimitOfPreserves (stalk k x) (limit.isLimit (C.pieces D))).isIso_π_app_of_le
    (C.index x) (fun J h => ?_) (fun J J' h h' => ?_) ((C.mem_carrier_cone_iff J x).1 hx)
  · exact supportedOn_restrictClosed (C.cone J).carrier _ x
      fun h1 => h ((C.mem_carrier_cone_iff J x).1 h1)
  · have h1 := isIso_stalk_restrictClosedMap (C.carrier_le h) ((const k X).obj (D.obj J)) (x := x)
      fun _ => (C.mem_carrier_cone_iff J' x).2 h'
    have h2 := hD (homOfLE h)
    refine (congrArg IsIso ((stalk k x).map_comp _ _)).mpr ?_
    have h3 : IsIso ((const k X).map (D.map (homOfLE h))) := inferInstance
    exact IsIso.comp_isIso' h1 (((restrictClosed k (C.cone J').carrier) ⋙ stalk k x).map_isIso _)

/-- **The stalks** of the sheaf at the points of `A_J` are `D(J)`. -/
theorem nonempty_stalk_localSystem_iso (J : N) {x : X} (hx : x ∈ (C.cone J).carrier) :
    Nonempty ((stalk k x).obj (C.localSystem D) ≅ D.obj J) := by
  have h1 := C.isIso_stalk_π hD J hx
  have h2 := isIso_stalk_toRestrictClosed (C.cone J).carrier ((const k X).obj (D.obj J)) hx
  exact ⟨@asIso _ _ _ _ _ h1 ≪≫ (@asIso _ _ _ _ _ h2).symm ≪≫ (constStalkIso k x).app (D.obj J)⟩

/-- **The sheaf given by a diagram of isomorphisms is locally constant.** Every point `x` has an
open neighborhood `U` such that the restriction of the sheaf to `U` is the constant sheaf `D(I)`,
where `I` is the greatest index with `x ∈ A_I`. -/
theorem exists_pullback_localSystem_iso (x : X) : ∃ U : Opens X, x ∈ U ∧
    Nonempty ((ModuleSheaf.pullback k (openIncl U)).obj (C.localSystem D) ≅
      (const k (TopCat.of U)).obj (D.obj (C.index x))) := by
  classical
  have := Fintype.ofFinite N
  let i := C.index x
  let U : Opens X := ⟨(⋃ J ∈ {J | ¬ J ≤ i}, ((C.cone J).carrier : Set X))ᶜ,
    ((Set.toFinite _).isClosed_biUnion fun J _ => (C.cone J).carrier.isClosed).isOpen_compl⟩
  have hU {y : X} (hy : y ∈ U) (J : N) (h : y ∈ (C.cone J).carrier) : J ≤ i := by
    by_contra h'
    exact hy (Set.mem_biUnion h' h)
  have hx : x ∈ U := fun h => by
    obtain ⟨J, hJ, h'⟩ := Set.mem_iUnion₂.1 h
    exact hJ ((C.mem_carrier_cone_iff J x).1 h')
  let P := ModuleSheaf.pullback k (openIncl U)
  have hz (J : N) (h : ¬ J ≤ i) : IsZero (P.obj ((C.pieces D).obj J)) :=
    (isZero_iff_stalk _).2 fun y => (supportedOn_restrictClosed (C.cone J).carrier _ (y : X)
      fun h' => h (hU y.2 J h')).of_iso ((pullbackStalkIso k (openIncl U) y).app _)
  let f (J : N) : (const k X).obj (D.obj i) ⟶ (C.pieces D).obj J :=
    if h : J ≤ i then (const k X).map (@inv _ _ _ _ (D.map (homOfLE h)) (hD _)) ≫
      (C.toPieces D).app J else 0
  let c : Cone (C.pieces D ⋙ P) :=
    { pt := P.obj ((const k X).obj (D.obj i))
      π :=
        { app J := P.map (f J)
          naturality J J' a := by
            refine (Category.id_comp _).trans ?_
            by_cases h' : J' ≤ i
            · have h : J ≤ i := (leOfHom a).trans h'
              refine Eq.trans (congrArg P.map ?_) (P.map_comp _ _)
              have h1 : (const k X).map (D.map a) ≫ (C.toPieces D).app J' =
                  (C.toPieces D).app J ≫ (C.pieces D).map a := (C.toPieces D).naturality a
              have h2 : @inv _ _ _ _ (D.map (homOfLE h')) (hD _) =
                  @inv _ _ _ _ (D.map (homOfLE h)) (hD _) ≫ D.map a := by
                have h3 := hD (homOfLE h)
                have h4 := hD (homOfLE h')
                rw [IsIso.eq_inv_comp, IsIso.comp_inv_eq, ← D.map_comp]
                rfl
              simp only [f, dite_eq_left h, dite_eq_left h']
              rw [h2, Functor.map_comp, Category.assoc, h1, ← Category.assoc]
            · exact (hz J' h').eq_of_tgt _ _ } }
  let ψ := (isLimitOfPreserves P (limit.isLimit (C.pieces D))).lift c
  have hψ : IsIso ψ := by
    refine (ModuleSheaf.isIso_iff_stalk _).2 fun y => ?_
    let J := C.index (y : X)
    have hJ : (y : X) ∈ (C.cone J).carrier := (C.mem_carrier_cone_iff J _).2 le_rfl
    have h1 : ψ ≫ P.map (limit.π (C.pieces D) J) = P.map (f J) :=
      (isLimitOfPreserves P (limit.isLimit (C.pieces D))).fac c J
    have h2 := (isIso_stalk_pullback_map_iff (openIncl U) y _).2 (C.isIso_stalk_π hD J hJ)
    have h3 : IsIso ((stalk k (openIncl U y)).map (f J)) := by
      have h4 := hD (homOfLE (hU y.2 J hJ))
      have h5 : IsIso ((const k X).map (@inv _ _ _ _ (D.map (homOfLE (hU y.2 J hJ))) h4)) :=
        inferInstance
      have h6 : IsIso ((stalk k (y : X)).map ((C.toPieces D).app J)) :=
        isIso_stalk_toRestrictClosed (C.cone J).carrier _ hJ
      simp only [f, dite_eq_left (hU y.2 J hJ)]
      rw [Functor.map_comp]
      exact IsIso.comp_isIso' inferInstance h6
    have h7 := (isIso_stalk_pullback_map_iff (openIncl U) y _).2 h3
    exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ h2 h7
      (((stalk k y).map_comp _ _).symm.trans (congrArg (stalk k y).map h1))
  exact ⟨U, hx, ⟨(asIso ψ).symm ≪≫ (constPullbackIso k (openIncl U)).app (D.obj i)⟩⟩

/-- **The sheaf given by a diagram of isomorphisms is conic** for the covering. -/
theorem isConic_localSystem : C.isConic k (C.localSystem D) := fun J => by
  have h : IsIso ((ModuleSheaf.pullback k (C.cone J).rayHom).map (limit.π (C.pieces D) J)) :=
    (ModuleSheaf.isIso_iff_stalk _).2 fun x => (isIso_stalk_pullback_map_iff _ x _).2
      (C.isIso_stalk_π hD J ((C.cone J).ray_mem x).1)
  exact (TopologicalCone.isConic_iff_of_isIso (limit.π (C.pieces D) J)).2
    (TopologicalCone.conicOn_restrictClosed ((C.cone J).isConic_const (D.obj J))).1

omit hD in
variable (D) in
/-- The maps `F^{A_J} ⟶ D(J)^{A_J}` for the sheaf `F = C.localSystem D`, as a morphism of
diagrams. -/
theorem exists_restriction_localSystem_hom :
    ∃ e : (C.restriction k).obj (C.localSystem D) ⟶ C.pieces D, ∀ J,
      (toRestrictClosed k (C.cone J).carrier).app (C.localSystem D) ≫ e.app J =
        limit.π (C.pieces D) J := by
  choose f hf _ using fun J => existsUnique_toRestrictClosed_comp
    (supportedOn_restrictClosed (C.cone J).carrier ((const k X).obj (D.obj J)))
      (limit.π (C.pieces D) J)
  refine ⟨{ app := f, naturality := fun J J' h => ?_ }, hf⟩
  refine (cancel_epi ((toRestrictClosed k (C.cone J).carrier).app (C.localSystem D))).1 ?_
  refine (toRestrictClosed_restrictClosedMap_assoc (C.carrier_le (leOfHom h)) _ (f J')).trans ?_
  refine (hf J').trans ((limit.w (C.pieces D) h).symm.trans ?_)
  exact (congrArg (· ≫ (C.pieces D).map h) (hf J)).symm.trans (Category.assoc _ _ _)

/-- **The restrictions** of the sheaf `F = C.localSystem D` to the sets `A_J` are constant:
`F^{A_J} ≅ D(J)^{A_J}`, compatible with the maps for `J ≤ J'`. -/
noncomputable def restrictionLocalSystemIso :
    (C.restriction k).obj (C.localSystem D) ≅ C.pieces D :=
  let e := (C.exists_restriction_localSystem_hom D).choose
  have h (J : N) : IsIso (e.app J) := by
    refine (ModuleSheaf.isIso_iff_stalk _).2 fun x => ?_
    by_cases hx : x ∈ (C.cone J).carrier
    · have h1 := C.isIso_stalk_π hD J hx
      have h2 := isIso_stalk_toRestrictClosed (C.cone J).carrier (C.localSystem D) hx
      have h3 := congrArg (stalk k x).map
        ((C.exists_restriction_localSystem_hom D).choose_spec J)
      exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ h2 h1
        (((stalk k x).map_comp _ _).symm.trans h3)
    · exact (supportedOn_restrictClosed (C.cone J).carrier _ x hx).isIso
        (supportedOn_restrictClosed (C.cone J).carrier _ x hx) _
  have : IsIso e := NatIso.isIso_of_isIso_app e
  asIso e

/-- **The diagram** `D` **is a model** of the sheaf that it gives. -/
noncomputable def SheafModel.ofLocalSystem : C.SheafModel (C.localSystem D) where
  diagram := D
  hom := C.toPieces D ≫ (C.restrictionLocalSystemIso hD).inv
  isIso_stalk J := by
    have h1 : IsIso ((stalk k (C.cone J).vertex).map ((C.toPieces D).app J)) :=
      isIso_stalk_toRestrictClosed _ _ (C.cone J).vertex_mem
    rw [NatTrans.comp_app, Functor.map_comp]
    infer_instance

end ConicCover
