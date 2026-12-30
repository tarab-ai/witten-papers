/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.OpenRestriction
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Local systems

A local system on a topological space is a sheaf of modules that is locally isomorphic to a constant
sheaf `V`, where `V` is a module of finite type. The support of a morphism between two local systems
is open and closed. So on a connected space a morphism that is zero on one stalk is zero.

## Main definitions

* `ModuleSheaf.IsLocalSystem G`: the sheaf `G` is a local system.
* `ModuleSheaf.IsLocalSystemOn Z G`: the restriction of `G` to the subset `Z` is a local system.

## Main results

* `ModuleSheaf.bijective_constSection_germ`: the elements of the stalk of the constant sheaf `V` are
  the germs of the constant sections `v`, for `v` in `V`.
* `ModuleSheaf.IsLocalSystem.isClopen_setOf_stalk_map_eq_zero`: the set of the points where a
  morphism between local systems is zero is open and closed.
* `ModuleSheaf.IsLocalSystem.eq_zero_of_stalk_map_eq_zero`,
  `ModuleSheaf.IsLocalSystemOn.stalk_map_eq_zero`: on a connected space, or a connected subset, a
  morphism between local systems is zero if it is zero on one stalk.
* `ModuleSheaf.IsLocalSystem.biprod`, `ModuleSheaf.IsLocalSystemOn.biprod`: the direct sum of two
  local systems.
* `ModuleSheaf.isLocalSystem_of_isOpen`: a sheaf that is a local system on the sets of an open
  covering is a local system.
-/

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ModuleSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}

/-! ### Sections and stalks of constant sheaves -/

section Constant

variable (V : ModuleCat.{u} k)

open StalkSkyscraperPresheafAdjunctionAuxs in
private theorem toSkyscraperPresheaf_top (x : X) [∀ U : Opens X, Decidable (x ∈ U)]
    {F : TopCat.Presheaf (ModuleCat.{u} k) X} {M : ModuleCat.{u} k} (φ : F.stalk x ⟶ M)
    (h : (skyscraperPresheaf x M).obj (op ⊤) = M) :
    (toSkyscraperPresheaf x φ).app (op ⊤) ≫ eqToHom h =
      F.germ ⊤ x (Opens.mem_top x) ≫ φ := by
  refine (congrArg (· ≫ _) (dite_eq_left (Opens.mem_top x))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (eqToHom_trans _ _)).trans ?_)
  exact Category.comp_id φ

/-- The map from `V` to the global sections of the constant sheaf `V`. -/
noncomputable abbrev constSection (X : TopCat.{u}) : V ⟶ ((const k X).obj V).obj.obj (op ⊤) :=
  (constAdj k X).unit.app V

/-- **The stalk of a constant sheaf**: the map from `V` to the stalk that maps `v` to the germ of
the constant section `v` is an isomorphism. -/
theorem isIso_constSection_germ (x : X) :
    IsIso (constSection V X ≫ ((const k X).obj V).presheaf.germ ⊤ x (Opens.mem_top x)) := by
  classical
  let A := (constAdj k X).comp (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x)
  have hx (M : ModuleCat.{u} k) : (skyscraperPresheaf x M).obj (op ⊤) = M :=
    ite_eq_left (Opens.mem_top x)
  have h0 : (const k X ⋙ stalk k x).IsEquivalence :=
    Functor.isEquivalence_of_iso (constStalkIso k x).symm
  have h1 : IsIso (A.unit.app V) := by
    have : IsIso A.unit := inferInstance
    infer_instance
  have h2 := toSkyscraperPresheaf_top x (F := ((const k X).obj V).presheaf) (𝟙 _) (hx _)
  rw [Category.comp_id] at h2
  rw [← h2, ← Category.assoc]
  exact IsIso.comp_isIso' h1 inferInstance

theorem bijective_constSection_germ (x : X) : Function.Bijective fun v : V =>
    ((const k X).obj V).presheaf.germ ⊤ x (Opens.mem_top x) (constSection V X v) := by
  have := isIso_constSection_germ V x
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

variable {V}

/-- A morphism from a constant sheaf is zero on the stalk at `x` if and only if the germs at `x` of
the images of the constant sections are zero. -/
theorem stalk_map_eq_zero_iff_germ {G : ModuleSheaf k X} (φ : (const k X).obj V ⟶ G) (x : X) :
    (stalk k x).map φ = 0 ↔ ∀ v : V, G.presheaf.germ ⊤ x (Opens.mem_top x)
      (φ.hom.app (op ⊤) (constSection V X v)) = 0 := by
  have h (v : V) : (stalk k x).map φ (((const k X).obj V).presheaf.germ ⊤ x (Opens.mem_top x)
      (constSection V X v)) = G.presheaf.germ ⊤ x (Opens.mem_top x)
        (φ.hom.app (op ⊤) (constSection V X v)) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x _ φ.hom _
  refine ⟨fun h0 v => by rw [← h, h0]; rfl, fun h0 => ?_⟩
  ext w
  obtain ⟨v, rfl⟩ := (bijective_constSection_germ V x).2 w
  exact (h v).trans (h0 v)

/-- If the module `V` is of finite type, the set of the points where a morphism from the constant
sheaf `V` is zero on the stalks is open. -/
theorem isOpen_setOf_stalk_map_eq_zero [Module.Finite k V] {G : ModuleSheaf k X}
    (φ : (const k X).obj V ⟶ G) : IsOpen {x : X | (stalk k x).map φ = 0} := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := V)
  let s (v : V) : G.obj.obj (op ⊤) := φ.hom.app (op ⊤) (constSection V X v)
  have h1 (v : V) : IsOpen {x : X | G.presheaf.germ ⊤ x (Opens.mem_top x) (s v) = 0} := by
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    obtain ⟨W, hW, i, j, h⟩ := G.presheaf.germ_eq x (Opens.mem_top x) (Opens.mem_top x) (s v) 0
      (Eq.trans hx (map_zero _).symm)
    refine ⟨W, fun y hy => ?_, W.isOpen, hW⟩
    have h2 := congrArg (G.presheaf.germ W y hy) h
    rw [map_zero, map_zero] at h2
    exact (TopCat.Presheaf.germ_res_apply G.presheaf i y hy (s v)).symm.trans h2
  have h2 : {x : X | (stalk k x).map φ = 0} =
      ⋂ v ∈ S, {x : X | G.presheaf.germ ⊤ x (Opens.mem_top x) (s v) = 0} := by
    ext x
    rw [Set.mem_ofPred_eq, stalk_map_eq_zero_iff_germ, Set.mem_iInter₂]
    refine ⟨fun h v _ => h v, fun h v => ?_⟩
    have h3 : v ∈ Submodule.span k (S : Set V) := hS ▸ Submodule.mem_top
    induction h3 using Submodule.span_induction with
    | mem v hv => exact h v hv
    | zero => rw [map_zero, map_zero, map_zero]
    | add v w _ _ hv hw => rw [map_add, map_add, map_add, hv, hw, add_zero]
    | smul a v _ hv => rw [map_smul, map_smul, map_smul, hv, smul_zero]
  rw [h2]
  exact S.finite_toSet.isOpen_biInter fun v _ => h1 v

/-- The set of the points where a morphism between constant sheaves is zero on the stalks is
closed. -/
theorem isClosed_setOf_stalk_map_eq_zero {W : ModuleCat.{u} k}
    (φ : (const k X).obj V ⟶ (const k X).obj W) : IsClosed {x : X | (stalk k x).map φ = 0} := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, stalk_map_eq_zero_iff_germ, not_forall] at hx
  obtain ⟨v, hv⟩ := hx
  obtain ⟨w, hw⟩ := (bijective_constSection_germ W x).2 (((const k X).obj W).presheaf.germ ⊤ x
    (Opens.mem_top x) (φ.hom.app (op ⊤) (constSection V X v)))
  have hw0 : w ≠ 0 := fun h => hv (by rw [← hw, h]; simp)
  obtain ⟨O, hO, i, j, h⟩ := ((const k X).obj W).presheaf.germ_eq x _ _ _ _ hw
  refine ⟨O, fun y hy h0 => hw0 ((bijective_constSection_germ W y).1 ?_), O.isOpen, hO⟩
  have h1 := congrArg (((const k X).obj W).presheaf.germ O y hy) h
  have h2 := (TopCat.Presheaf.germ_res_apply ((const k X).obj W).presheaf i y hy _).symm.trans
    (h1.trans (TopCat.Presheaf.germ_res_apply ((const k X).obj W).presheaf j y hy _))
  refine h2.trans (((stalk_map_eq_zero_iff_germ φ y).1 h0 v).trans ?_)
  simp

end Constant

/-! ### Local systems -/

/-- The inverse image of a morphism is zero on the stalk at `x` if and only if the morphism is zero
on the stalk at `f x`. -/
theorem stalk_map_pullback_map_eq_zero_iff (f : X ⟶ Y) {G G' : ModuleSheaf k Y} (φ : G ⟶ G')
    (x : X) : (stalk k x).map ((pullback k f).map φ) = 0 ↔ (stalk k (f x)).map φ = 0 := by
  have h := (pullbackStalkIso k f x).hom.naturality φ
  rw [← cancel_mono ((pullbackStalkIso k f x).hom.app G'), zero_comp,
    ← cancel_epi ((pullbackStalkIso k f x).hom.app G), comp_zero]
  exact h.congr_left

/-- **A local system**: a sheaf that is locally the constant sheaf given by a module of finite
type. -/
def IsLocalSystem (G : ModuleSheaf k X) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ V : ModuleCat.{u} k, Module.Finite k V ∧
    Nonempty ((pullback k (openIncl U)).obj G ≅ (const k (TopCat.of U)).obj V)

/-- A sheaf that is constant on the open set `U` has a constant inverse image under a map to `U`. -/
private theorem nonempty_pullback_iso (f : X ⟶ Y) {G : ModuleSheaf k Y} {U : Opens Y}
    (hf : ∀ x, f x ∈ U) {V : ModuleCat.{u} k}
    (e : (pullback k (openIncl U)).obj G ≅ (const k (TopCat.of U)).obj V) :
    Nonempty ((pullback k f).obj G ≅ (const k X).obj V) := by
  let g : X ⟶ TopCat.of U := TopCat.ofHom ⟨fun x => ⟨f x, hf x⟩, by fun_prop⟩
  exact ⟨(pullbackComp k g (openIncl U)).app G ≪≫ (pullback k g).mapIso e ≪≫
      (constPullbackIso k g).app V⟩

namespace IsLocalSystem

variable {G G' : ModuleSheaf k X}

theorem of_iso (hG : IsLocalSystem G) (e : G ≅ G') : IsLocalSystem G' := fun x => by
  obtain ⟨U, hx, V, hV, ⟨e'⟩⟩ := hG x
  exact ⟨U, hx, V, hV, ⟨(pullback k (openIncl U)).mapIso e.symm ≪≫ e'⟩⟩

theorem _root_.ModuleSheaf.isLocalSystem_const (V : ModuleCat.{u} k) [Module.Finite k V] :
    IsLocalSystem ((const k X).obj V) := fun _ =>
  ⟨⊤, trivial, V, inferInstance, ⟨(constPullbackIso k _).app V⟩⟩

/-- The inverse image of a local system is a local system. -/
theorem pullback {G : ModuleSheaf k Y} (hG : IsLocalSystem G) (f : X ⟶ Y) :
    IsLocalSystem ((ModuleSheaf.pullback k f).obj G) := fun x => by
  obtain ⟨U, hx, V, hV, ⟨e⟩⟩ := hG (f x)
  obtain ⟨e'⟩ := nonempty_pullback_iso (openIncl ((Opens.map f).obj U) ≫ f) (fun y => y.2) e
  exact ⟨(Opens.map f).obj U, hx, V, hV, ⟨((pullbackComp k _ f).app G).symm ≪≫ e'⟩⟩

/-- The stalks of a local system are of finite type. -/
theorem finite_stalk (hG : IsLocalSystem G) (x : X) : Module.Finite k ((stalk k x).obj G) := by
  obtain ⟨U, hx, V, hV, ⟨e⟩⟩ := hG x
  let y : TopCat.of U := ⟨x, hx⟩
  let e' : V ≅ (stalk k x).obj G := ((constStalkIso k (X := TopCat.of U) y).app V).symm ≪≫
    (stalk k (X := TopCat.of U) y).mapIso e.symm ≪≫ (pullbackStalkIso k (openIncl U) y).app G
  exact Module.Finite.equiv e'.toLinearEquiv

/-- **The set of the points where a morphism between local systems is zero** on the stalks is open
and closed. -/
theorem isClopen_setOf_stalk_map_eq_zero (hG : IsLocalSystem G) (hG' : IsLocalSystem G')
    (φ : G ⟶ G') : IsClopen {x : X | (stalk k x).map φ = 0} := by
  have key (x : X) : ∃ W : Opens X, x ∈ W ∧
      IsClopen (((↑) : W → X) ⁻¹' {x : X | (stalk k x).map φ = 0}) := by
    obtain ⟨U, hU, V, hV, ⟨e⟩⟩ := hG x
    obtain ⟨U', hU', V', -, ⟨e'⟩⟩ := hG' x
    obtain ⟨d⟩ := nonempty_pullback_iso (openIncl (U ⊓ U')) (fun y => y.2.1) e
    obtain ⟨d'⟩ := nonempty_pullback_iso (openIncl (U ⊓ U')) (fun y => y.2.2) e'
    let ψ := d.inv ≫ (ModuleSheaf.pullback k (openIncl (U ⊓ U'))).map φ ≫ d'.hom
    have h : ((↑) : ↥(U ⊓ U') → X) ⁻¹' {x : X | (stalk k x).map φ = 0} =
        {y : TopCat.of ↥(U ⊓ U') | (stalk k y).map ψ = 0} := by
      ext y
      refine (stalk_map_pullback_map_eq_zero_iff (openIncl (U ⊓ U')) φ y).symm.trans ?_
      rw [Set.mem_ofPred_eq, Functor.map_comp, Functor.map_comp, ← Functor.mapIso_inv,
        ← Functor.mapIso_hom _ d', Preadditive.IsIso.comp_left_eq_zero,
        Preadditive.IsIso.comp_right_eq_zero]
    refine ⟨U ⊓ U', ⟨hU, hU'⟩, ?_⟩
    rw [h]
    exact ⟨isClosed_setOf_stalk_map_eq_zero ψ, isOpen_setOf_stalk_map_eq_zero ψ⟩
  have h1 {S : Set X} (h : ∀ x, ∃ W : Opens X, x ∈ W ∧ IsOpen (((↑) : W → X) ⁻¹' S)) :
      IsOpen S := isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨W, hW, h⟩ := h x
    refine ⟨_, ?_, W.isOpen.isOpenMap_subtypeVal _ h, ⟨x, hW⟩, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  exact ⟨isOpen_compl_iff.1 (h1 fun x => (key x).imp fun W hW => ⟨hW.1, hW.2.compl.isOpen⟩),
    h1 fun x => (key x).imp fun W hW => ⟨hW.1, hW.2.isOpen⟩⟩

/-- **A morphism between local systems on a connected space is zero if it is zero on one stalk.** -/
theorem eq_zero_of_stalk_map_eq_zero [PreconnectedSpace X] (hG : IsLocalSystem G)
    (hG' : IsLocalSystem G') {φ : G ⟶ G'} {x : X} (h : (stalk k x).map φ = 0) : φ = 0 := by
  have h1 := (hG.isClopen_setOf_stalk_map_eq_zero hG' φ).eq_univ ⟨x, h⟩
  refine hom_ext_stalk fun y => ?_
  have h2 : (stalk k y).map φ = 0 := h1.ge (Set.mem_univ y)
  exact h2.trans ((stalk k y).map_zero _ _).symm

end IsLocalSystem

/-! ### Local systems on subsets -/

/-- The inclusion of a subset. -/
abbrev subsetIncl (Z : Set X) : TopCat.of Z ⟶ X := TopCat.ofHom ⟨Subtype.val, by fun_prop⟩

/-- The restriction of the sheaf `G` to the subset `Z` is a local system. -/
def IsLocalSystemOn (Z : Set X) (G : ModuleSheaf k X) : Prop :=
  IsLocalSystem ((pullback k (subsetIncl Z)).obj G)

theorem IsLocalSystem.isLocalSystemOn {G : ModuleSheaf k X} (hG : IsLocalSystem G) (Z : Set X) :
    IsLocalSystemOn Z G := hG.pullback _

namespace IsLocalSystemOn

variable {Z Z' : Set X} {G G' : ModuleSheaf k X}

theorem of_iso (hG : IsLocalSystemOn Z G) (e : G ≅ G') : IsLocalSystemOn Z G' :=
  IsLocalSystem.of_iso hG ((pullback k (subsetIncl Z)).mapIso e)

theorem mono (hG : IsLocalSystemOn Z G) (h : Z' ⊆ Z) : IsLocalSystemOn Z' G :=
  (IsLocalSystem.pullback hG (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩)).of_iso
    ((pullbackComp k _ (subsetIncl Z)).app G).symm

/-- **A morphism between sheaves that are local systems on the connected set `Z` is zero on all
stalks at the points of `Z` if it is zero on one of them.** -/
theorem stalk_map_eq_zero (hZ : IsPreconnected Z) (hG : IsLocalSystemOn Z G)
    (hG' : IsLocalSystemOn Z G') {φ : G ⟶ G'} {x : X} (hx : x ∈ Z) (h : (stalk k x).map φ = 0)
    {y : X} (hy : y ∈ Z) : (stalk k y).map φ = 0 := by
  have : PreconnectedSpace (TopCat.of Z) := Subtype.preconnectedSpace hZ
  have h1 := IsLocalSystem.eq_zero_of_stalk_map_eq_zero hG hG'
    ((stalk_map_pullback_map_eq_zero_iff (subsetIncl Z) φ ⟨x, hx⟩).2 h)
  refine (stalk_map_pullback_map_eq_zero_iff (subsetIncl Z) φ ⟨y, hy⟩).1 ?_
  rw [h1]
  exact (stalk k _).map_zero _ _

end IsLocalSystemOn

/-! ### Direct sums, and local systems on open coverings -/

variable {G G' : ModuleSheaf k X} {T : Set X}

/-- The direct sum of two local systems is a local system. -/
theorem IsLocalSystem.biprod (hG : IsLocalSystem G) (hG' : IsLocalSystem G') :
    IsLocalSystem (G ⊞ G') := fun x => by
  obtain ⟨U, hx, V, hV, ⟨e⟩⟩ := hG x
  obtain ⟨U', hx', V', hV', ⟨e'⟩⟩ := hG' x
  obtain ⟨u⟩ := nonempty_pullback_iso (openIncl (U ⊓ U')) (fun y => y.2.1) e
  obtain ⟨u'⟩ := nonempty_pullback_iso (openIncl (U ⊓ U')) (fun y => y.2.2) e'
  have h1 : PreservesBinaryBiproducts (ModuleSheaf.pullback k (openIncl (U ⊓ U'))) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  have h2 : PreservesBinaryBiproducts (const k (TopCat.of (U ⊓ U' : Opens X))) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  exact ⟨U ⊓ U', ⟨hx, hx'⟩, V ⊞ V',
    Module.Finite.equiv (ModuleCat.biprodIsoProd V V').symm.toLinearEquiv,
    ⟨(ModuleSheaf.pullback k (openIncl (U ⊓ U'))).mapBiprod G G' ≪≫ biprod.mapIso u u' ≪≫
      ((const k (TopCat.of (U ⊓ U' : Opens X))).mapBiprod V V').symm⟩⟩

/-- The direct sum of two sheaves that are local systems on `T` is a local system on `T`. -/
theorem IsLocalSystemOn.biprod (hG : IsLocalSystemOn T G) (hG' : IsLocalSystemOn T G') :
    IsLocalSystemOn T (G ⊞ G') :=
  have : PreservesBinaryBiproducts (ModuleSheaf.pullback k (subsetIncl T)) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  IsLocalSystem.of_iso (IsLocalSystem.biprod hG hG')
    ((ModuleSheaf.pullback k (subsetIncl T)).mapBiprod G G').symm

/-- The zero sheaf is a local system. -/
theorem isLocalSystem_of_isZero (hG : IsZero G) : IsLocalSystem G :=
  (isLocalSystem_const (.of k PUnit)).of_iso
    ((((const k X).map_isZero (ModuleCat.isZero_of_subsingleton (.of k PUnit)))).iso hG)

/-- A sheaf is a local system if every point lies in an open set on which it is a local system. -/
theorem isLocalSystem_of_isOpen
    (h : ∀ x, ∃ T : Set X, IsOpen T ∧ x ∈ T ∧ IsLocalSystemOn T G) : IsLocalSystem G := fun x => by
  obtain ⟨T, hT, hx, hG⟩ := h x
  obtain ⟨U, hxU, V, hV, ⟨e⟩⟩ := hG ⟨x, hx⟩
  let W : Opens X := ⟨Subtype.val '' (U : Set T), hT.isOpenMap_subtypeVal _ U.isOpen⟩
  have hW (w : W) : ∃ h : (w : X) ∈ T, ⟨w, h⟩ ∈ U := by
    obtain ⟨w, ⟨t, ht, rfl⟩⟩ := w
    exact ⟨t.2, ht⟩
  let g : TopCat.of W ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun w => ⟨⟨w, (hW w).1⟩, (hW w).2⟩, by fun_prop⟩
  exact ⟨W, ⟨⟨x, hx⟩, hxU, rfl⟩, V, hV, ⟨(pullbackComp k g (openIncl U ≫ subsetIncl T)).app G ≪≫
    (ModuleSheaf.pullback k g).mapIso ((pullbackComp k (openIncl U) (subsetIncl T)).app G ≪≫ e) ≪≫
      (constPullbackIso k g).app V⟩⟩

end ModuleSheaf
