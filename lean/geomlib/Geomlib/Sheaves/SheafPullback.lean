/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# The inverse image of sheaves of modules

Let `k` be a ring. For a continuous map `f : X ⟶ Y` the inverse image `f⁻¹` of sheaves of
`k`-modules is an exact functor, so it acts on the groups of extensions: `f^* : Extⁿ(F, G) →
Extⁿ(f⁻¹ F, f⁻¹ G)`. For the inclusion `i` of a closed subset the direct image `i_*` is exact, and
`i^*` is an isomorphism if the stalks of `G` outside the subset are zero.

The maps `(f ≫ g)^*` and `f^* ∘ g^*` have different targets. They are compared by the relation
`Ext.IsoRel`: two classes correspond to each other under some isomorphisms of the sheaves. This is
enough for all statements of the form "zero if and only if zero" and "bijective if and only if
bijective". For the constant sheaves the canonical isomorphisms `f⁻¹ M_Y ≅ M_X` are compatible with
compositions, and `ModuleSheaf.extConstPullback` is a functor of the space.

The instances are stated for the spaces `TopCat.of S`, because the instance search reduces the
underlying type of `TopCat.of S` to `S`. They apply to all objects of `TopCat`.

## Main definitions

* `CategoryTheory.Abelian.Ext.congrIso`: the isomorphism of the groups of extensions given by
  isomorphisms of the two objects.
* `CategoryTheory.Abelian.Ext.IsoRel`: two classes correspond to each other under isomorphisms.
* `ModuleSheaf k X`: the category of the sheaves of `k`-modules on `X`.
* `ModuleSheaf.pullback`, `ModuleSheaf.pushforward`, `ModuleSheaf.stalk`, `ModuleSheaf.const`: the
  inverse image, the direct image, the stalk and the constant sheaf, as functors.
* `ModuleSheaf.pullbackStalkIso`: the stalk of `f⁻¹ F` at `x` is the stalk of `F` at `f x`.
* `ModuleSheaf.extPullback`: the inverse image of extensions.
* `ModuleSheaf.extConstPullback`: the inverse image `Extⁿ(M_Y, N_Y) → Extⁿ(M_X, N_X)` for constant
  sheaves.
* `ModuleSheaf.supportedOn`: the Serre class of the sheaves with stalks zero outside a subset.

## Main results

* `ModuleSheaf.preservesFiniteLimits_pullback`: the inverse image is exact.
* `ModuleSheaf.germ_pullbackStalkIso_inv`: the isomorphism of the stalks maps the germ of a section
  to the germ of its inverse image.
* `ModuleSheaf.pullbackStalkIso_inv_comp_stalk_counit`: the counit `f⁻¹ f_* K ⟶ K` on stalks.
* `ModuleSheaf.extPullback_comp_eq_zero_iff`, `ModuleSheaf.bijective_extPullback_comp_iff`: the
  inverse image of extensions under a composition.
* `ModuleSheaf.extConstPullback_comp`, `ModuleSheaf.extConstPullback_id`: the inverse image for
  constant sheaves is a functor.
* `ModuleSheaf.preservesFiniteColimits_pushforward`: the direct image under a closed embedding is
  exact.
* `ModuleSheaf.bijective_extPullback_of_isClosedEmbedding`: the restriction of extensions to a
  closed subset.
* `ModuleSheaf.ext_eq_zero_of_supportedOn`: `Extⁿ(F, G) = 0` if `F` is zero on a closed subset and
  `G` is zero outside.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology ZeroObject

universe w w' v v' u u'

namespace CategoryTheory.Abelian.Ext

section IsoRel

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] {F G F' G' F'' G'' : C} {n : ℕ}

/-- The isomorphism `Extⁿ(F, G) = Extⁿ(F', G')` given by isomorphisms `F ≅ F'` and `G ≅ G'`. -/
noncomputable def congrIso (e : F ≅ F') (e' : G ≅ G') : Ext.{w} F G n ≃+ Ext.{w} F' G' n where
  toFun a := (mk₀ e.inv).comp (a.comp (mk₀ e'.hom) (add_zero n)) (zero_add n)
  invFun a := (mk₀ e.hom).comp (a.comp (mk₀ e'.inv) (add_zero n)) (zero_add n)
  left_inv a := by simp
  right_inv a := by simp
  map_add' a b := by simp

theorem congrIso_apply (e : F ≅ F') (e' : G ≅ G') (a : Ext.{w} F G n) :
    congrIso e e' a = (mk₀ e.inv).comp (a.comp (mk₀ e'.hom) (add_zero n)) (zero_add n) := rfl

/-- `Ext.congrIso` as a homomorphism. For categories of sheaves the coercion of an isomorphism of
groups of extensions to a homomorphism is slow, and this definition avoids it. -/
noncomputable def congrIsoHom (e : F ≅ F') (e' : G ≅ G') : Ext.{w} F G n →+ Ext.{w} F' G' n :=
  (congrIso e e').toAddMonoidHom

theorem congrIsoHom_apply (e : F ≅ F') (e' : G ≅ G') (a : Ext.{w} F G n) :
    congrIsoHom e e' a = congrIso e e' a := rfl

theorem congrIso_eq_zero_iff (e : F ≅ F') (e' : G ≅ G') {a : Ext.{w} F G n} :
    congrIso e e' a = 0 ↔ a = 0 := (congrIso e e').map_eq_zero_iff

theorem congrIso_trans (e : F ≅ F') (e' : G ≅ G') (d : F' ≅ F'') (d' : G' ≅ G'')
    (a : Ext.{w} F G n) :
    congrIso (e ≪≫ d) (e' ≪≫ d') a = congrIso d d' (congrIso e e' a) := by
  rw [congrIso_apply, congrIso_apply, congrIso_apply, Iso.trans_inv, Iso.trans_hom,
    ← mk₀_comp_mk₀, ← mk₀_comp_mk₀]
  simp only [comp_assoc_of_second_deg_zero, comp_assoc_of_third_deg_zero]

theorem mapExactFunctor_congrIso (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P]
    [PreservesFiniteColimits P] (e : F ≅ F') (e' : G ≅ G') (a : Ext.{w} F G n) :
    ((congrIso e e' a).mapExactFunctor P : Ext.{w'} _ _ n) =
      congrIso (P.mapIso e) (P.mapIso e') (a.mapExactFunctor P) := by
  simp [congrIso_apply, mapExactFunctor_comp, mapExactFunctor_mk₀]

theorem mapExactFunctor_eq_congrIso {P Q : C ⥤ D} [P.Additive] [PreservesFiniteLimits P]
    [PreservesFiniteColimits P] [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (e : P ≅ Q) (a : Ext.{w} F G n) : (a.mapExactFunctor Q : Ext.{w'} _ _ n) =
      congrIso (e.app F) (e.app G) (a.mapExactFunctor P) := by
  have h : (a.mapExactFunctor P : Ext.{w'} _ _ n).comp (mk₀ (e.app G).hom) (add_zero n) =
      (mk₀ (e.app F).hom).comp (a.mapExactFunctor Q) (zero_add n) :=
    mapExactFunctor_comp_mk₀_natTransApp a e.hom
  rw [congrIso_apply, h]
  simp

/-- The class `a : Ext F G n` corresponds to `a' : Ext F' G' n` under two isomorphisms `F ≅ F'` and
`G ≅ G'`. -/
def IsoRel (a : Ext.{w} F G n) (a' : Ext.{w} F' G' n) : Prop :=
  ∃ (e : F ≅ F') (e' : G ≅ G'),
    a.comp (mk₀ e'.hom) (add_zero n) = (mk₀ e.hom).comp a' (zero_add n)

theorem IsoRel.refl (a : Ext.{w} F G n) : IsoRel a a := ⟨Iso.refl _, Iso.refl _, by simp⟩

theorem IsoRel.symm {a : Ext.{w} F G n} {a' : Ext.{w} F' G' n} (h : IsoRel a a') :
    IsoRel a' a := by
  obtain ⟨e, e', h⟩ := h
  refine ⟨e.symm, e'.symm, ?_⟩
  have h1 := congrArg (fun x => (mk₀ e.inv).comp (x.comp (mk₀ e'.inv) (add_zero n))
    (zero_add n)) h
  simpa using h1.symm

theorem IsoRel.trans {a : Ext.{w} F G n} {a' : Ext.{w} F' G' n} {a'' : Ext.{w} F'' G'' n}
    (h : IsoRel a a') (h' : IsoRel a' a'') : IsoRel a a'' := by
  obtain ⟨e, e', h⟩ := h
  obtain ⟨d, d', h'⟩ := h'
  refine ⟨e ≪≫ d, e' ≪≫ d', ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, ← mk₀_comp_mk₀, ← mk₀_comp_mk₀, ← comp_assoc_of_third_deg_zero,
    h, comp_assoc_of_third_deg_zero, h', comp_assoc_of_second_deg_zero]

theorem IsoRel.eq_zero_iff {a : Ext.{w} F G n} {a' : Ext.{w} F' G' n} (h : IsoRel a a') :
    a = 0 ↔ a' = 0 := by
  have key {F G F' G' : C} {a : Ext.{w} F G n} {a' : Ext.{w} F' G' n} (h : IsoRel a a')
      (h0 : a' = 0) : a = 0 := by
    obtain ⟨e, e', h⟩ := h
    subst h0
    simpa using congrArg (fun x => x.comp (mk₀ e'.inv) (add_zero n)) h
  exact ⟨key h.symm, key h⟩

theorem exists_isoRel (e : F ≅ F') (e' : G ≅ G') (a : Ext.{w} F G n) :
    ∃ a' : Ext.{w} F' G' n, IsoRel a a' :=
  ⟨(mk₀ e.inv).comp (a.comp (mk₀ e'.hom) (add_zero n)) (zero_add n), e, e', by simp⟩

theorem IsoRel.mapExactFunctor {a : Ext.{w} F G n} {a' : Ext.{w} F' G' n} (h : IsoRel a a')
    (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P] :
    IsoRel (a.mapExactFunctor P : Ext.{w'} _ _ n) (a'.mapExactFunctor P) := by
  obtain ⟨e, e', h⟩ := h
  refine ⟨P.mapIso e, P.mapIso e', ?_⟩
  simpa [mapExactFunctor_comp, mapExactFunctor_mk₀] using
    congrArg (fun x => (x.mapExactFunctor P : Ext.{w'} _ _ n)) h

theorem isoRel_mapExactFunctor_of_natIso {P Q : C ⥤ D} [P.Additive] [PreservesFiniteLimits P]
    [PreservesFiniteColimits P] [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (e : P ≅ Q) (a : Ext.{w} F G n) :
    IsoRel (a.mapExactFunctor P : Ext.{w'} _ _ n) (a.mapExactFunctor Q) :=
  ⟨e.app F, e.app G, mapExactFunctor_comp_mk₀_natTransApp a e.hom⟩

end IsoRel

end CategoryTheory.Abelian.Ext

/-! ### Uniqueness of left adjoints, for compositions -/

section Coherence

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- Uniqueness of left adjoints for a composition of two functors. -/
private theorem leftAdjointUniq_comp_app {cZ : A ⥤ B} {R : B ⥤ A} {pg : B ⥤ C} {Rg : C ⥤ B}
    {pf : C ⥤ D} {Rf : D ⥤ C} {pfg : B ⥤ D} {cY : A ⥤ C} {cX : A ⥤ D} (aZ : cZ ⊣ R) (ag : pg ⊣ Rg)
    (af : pf ⊣ Rf) (afg : pfg ⊣ Rf ⋙ Rg) (aY : cY ⊣ Rg ⋙ R) (aX : cX ⊣ Rf ⋙ Rg ⋙ R) (M : A) :
    (afg.leftAdjointUniq (ag.comp af)).hom.app (cZ.obj M) ≫
      pf.map (((aZ.comp ag).leftAdjointUniq aY).hom.app M) ≫
        ((aY.comp af).leftAdjointUniq aX).hom.app M =
      (Adjunction.leftAdjointUniq (G := Rf ⋙ Rg ⋙ R) (aZ.comp afg) aX).hom.app M := by
  refine (Adjunction.homEquiv (G := Rf ⋙ Rg ⋙ R) (aZ.comp afg) M _).injective ?_
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  have h1 := congrArg R.map (Adjunction.unit_leftAdjointUniq_hom_app afg (ag.comp af) (cZ.obj M))
  have h2 := Adjunction.unit_leftAdjointUniq_hom_app (aZ.comp ag) aY M
  have h3 := Adjunction.unit_leftAdjointUniq_hom_app (aY.comp af) aX M
  have h4 := congrArg (fun φ => R.map (Rg.map φ))
    (af.unit.naturality (((aZ.comp ag).leftAdjointUniq aY).hom.app M))
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.map_comp, Category.assoc,
    Functor.id_map] at h1 h2 h3 h4 ⊢
  rw [reassoc_of% h1, ← h3, ← h2, Category.assoc, Category.assoc, reassoc_of% h4]

/-- Uniqueness of left adjoints for the identity functor. -/
private theorem leftAdjointUniq_id_app {c : A ⥤ B} {R : B ⥤ A} {p : B ⥤ B} (a : c ⊣ R)
    (ap : p ⊣ 𝟭 B) (M : A) : (ap.leftAdjointUniq Adjunction.id).hom.app (c.obj M) =
      (Adjunction.leftAdjointUniq (G := R) (a.comp ap) a).hom.app M := by
  refine (Adjunction.homEquiv (G := R) (a.comp ap) M _).injective ?_
  refine Eq.trans ?_ (Adjunction.homEquiv_leftAdjointUniq_hom_app (a.comp ap) a M).symm
  rw [Adjunction.homEquiv_unit]
  have h1 := congrArg R.map (Adjunction.unit_leftAdjointUniq_hom_app ap Adjunction.id (c.obj M))
  simp only [Adjunction.comp_unit_app, Functor.map_comp, Category.assoc, Functor.id_map,
    Adjunction.id_unit, NatTrans.id_app] at h1 ⊢
  exact (congrArg (a.unit.app M ≫ ·) (h1.trans (R.map_id _))).trans (Category.comp_id _)

end Coherence

open Abelian

/-- The category of the sheaves of `k`-modules on the topological space `X`. -/
abbrev ModuleSheaf (k : Type u) [Ring k] (X : TopCat.{u}) := TopCat.Sheaf (ModuleCat.{u} k) X

namespace ModuleSheaf

variable (k : Type u) [Ring k] {X Y Z : TopCat.{u}}
  {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]

/-- The sheaves of `k`-modules form an abelian category. The name keeps the terms small. -/
noncomputable instance instAbelian : Abelian (ModuleSheaf k (TopCat.of S)) := sheafIsAbelian

/-- The groups of extensions of sheaves of `k`-modules are small. -/
instance instHasExt : HasExt.{u} (ModuleSheaf k (TopCat.of S)) :=
  IsGrothendieckAbelian.hasExt (ModuleSheaf k (TopCat.of S))

/-! ### The inverse image is exact -/

/-- The inverse image of sheaves of `k`-modules. -/
noncomputable abbrev pullback (f : X ⟶ Y) : ModuleSheaf k Y ⥤ ModuleSheaf k X :=
  TopCat.Sheaf.pullback _ f

/-- The direct image of sheaves of `k`-modules. -/
noncomputable abbrev pushforward (f : X ⟶ Y) : ModuleSheaf k X ⥤ ModuleSheaf k Y :=
  TopCat.Sheaf.pushforward _ f

/-- The adjunction between the inverse image and the direct image. -/
noncomputable abbrev adj (f : X ⟶ Y) : pullback k f ⊣ pushforward k f :=
  TopCat.Sheaf.pullbackPushforwardAdjunction _ f

theorem preservesFiniteLimits_pullback (f : X ⟶ Y) : PreservesFiniteLimits (pullback k f) := by
  have h : PreservesFiniteLimits (Opens.map f) := inferInstance
  have := flat_of_preservesFiniteLimits (Opens.map f)
  have : PreservesFiniteLimits ((Opens.map f).op.lan :
      ((Opens Y)ᵒᵖ ⥤ ModuleCat.{u} k) ⥤ ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} k)) :=
    lan_preservesFiniteLimits_of_flat _ _
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map f) (ModuleCat.{u} k) _ _

section

variable (f : TopCat.of S ⟶ TopCat.of T)

instance : PreservesFiniteLimits (pullback k f) := preservesFiniteLimits_pullback k f

instance : PreservesColimitsOfSize.{u, u} (pullback k f) := (adj k f).leftAdjoint_preservesColimits

instance : PreservesFiniteColimits (pullback k f) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

instance : (pullback k f).Additive := Functor.additive_of_preserves_binary_products _

instance : PreservesLimitsOfSize.{u, u} (pushforward k f) := (adj k f).rightAdjoint_preservesLimits

instance : PreservesFiniteLimits (pushforward k f) := PreservesLimitsOfSize.preservesFiniteLimits _

instance : (pushforward k f).Additive := (adj k f).right_adjoint_additive

end

/-- `(f ≫ g)⁻¹ = f⁻¹ g⁻¹`. -/
noncomputable def pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback k (f ≫ g) ≅ pullback k g ⋙ pullback k f :=
  (adj k (f ≫ g)).leftAdjointUniq ((adj k g).comp (adj k f))

/-- `id⁻¹ = id`. -/
noncomputable def pullbackId (X : TopCat.{u}) : pullback k (𝟙 X) ≅ 𝟭 _ :=
  (adj k (𝟙 X)).leftAdjointUniq Adjunction.id

/-- The stalk at the point `x`, as a functor. -/
noncomputable abbrev stalk (x : X) : ModuleSheaf k X ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ x

section

private theorem stalk_instances (x : X) : PreservesFiniteLimits (stalk k x) ∧
    PreservesColimitsOfSize.{u, u} (stalk k x) ∧ (stalk k x).Additive :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable (x : TopCat.of S)

instance : PreservesFiniteLimits (stalk k x) := (stalk_instances k x).1

instance : PreservesColimitsOfSize.{u, u} (stalk k x) := (stalk_instances k x).2.1

instance : PreservesFiniteColimits (stalk k x) := PreservesColimitsOfSize.preservesFiniteColimits _

instance : (stalk k x).Additive := (stalk_instances k x).2.2

end

open scoped Classical in
/-- The stalk of the inverse image: `(f⁻¹ F)_x = F_{f x}`. -/
noncomputable def pullbackStalkIso (f : X ⟶ Y) (x : X) :
    pullback k f ⋙ stalk k x ≅ stalk k (f x) :=
  ((adj k f).comp (stalkSkyscraperSheafAdjunction x)).leftAdjointUniq
    (stalkSkyscraperSheafAdjunction (f x))

section

open StalkSkyscraperPresheafAdjunctionAuxs

variable {k} (x : X) [∀ U : Opens X, Decidable (x ∈ U)]

private theorem skyscraperPresheaf_obj_eq (M : ModuleCat.{u} k) {U : Opens X} (h : x ∈ U) :
    (skyscraperPresheaf x M).obj (op U) = M := ite_eq_left h

private theorem toSkyscraperPresheaf_app_comp {F : TopCat.Presheaf (ModuleCat.{u} k) X}
    {M : ModuleCat.{u} k} (φ : F.stalk x ⟶ M) {U : Opens X} (h : x ∈ U) :
    (toSkyscraperPresheaf x φ).app (op U) ≫ eqToHom (skyscraperPresheaf_obj_eq x M h) =
      F.germ U x h ≫ φ := by
  refine (congrArg (· ≫ _) (dite_eq_left h)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (eqToHom_trans _ _)).trans ?_)
  exact Category.comp_id φ

private theorem skyscraperPresheafFunctor_map_app_comp {M N : ModuleCat.{u} k} (φ : M ⟶ N)
    {U : Opens X} (h : x ∈ U) :
    (SkyscraperPresheafFunctor.map' x φ).app (op U) ≫ eqToHom (skyscraperPresheaf_obj_eq x N h) =
      eqToHom (skyscraperPresheaf_obj_eq x M h) ≫ φ := by
  refine (congrArg (· ≫ _) (dite_eq_left h)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (eqToHom_trans _ _)).trans ?_)
  exact Category.comp_id φ

end

/-- The germ at `f x` of a section `s` of `F` corresponds to the germ at `x` of the inverse image of
`s`. -/
@[reassoc]
theorem germ_pullbackStalkIso_inv (f : X ⟶ Y) (x : X) (F : ModuleSheaf k Y) {V : Opens Y}
    (hx : f x ∈ V) : F.presheaf.germ V (f x) hx ≫ (pullbackStalkIso k f x).inv.app F =
      ((adj k f).unit.app F).hom.app (op V) ≫
        ((pullback k f).obj F).presheaf.germ ((Opens.map f).obj V) x hx := by
  classical
  let A := (adj k f).comp (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x)
  let B := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) (f x)
  have h : B.homEquiv _ _ ((pullbackStalkIso k f x).inv.app F) = A.unit.app F :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app B A F
  have h1 := congrArg (fun φ => φ.hom.app (op V) ≫
    eqToHom (skyscraperPresheaf_obj_eq (f x) (((pullback k f).obj F).presheaf.stalk x) hx)) h
  have h2 := toSkyscraperPresheaf_app_comp (f x) (F := F.presheaf) (𝟙 _) hx
  have h3 := toSkyscraperPresheaf_app_comp x (F := ((pullback k f).obj F).presheaf) (𝟙 _)
    (U := (Opens.map f).obj V) hx
  have h4 := skyscraperPresheafFunctor_map_app_comp (f x) ((pullbackStalkIso k f x).inv.app F) hx
  rw [Category.comp_id] at h2 h3
  refine (congrArg (· ≫ _) h2.symm).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) h4.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact h1.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h3))

/-- The stalks of the sheaf associated with a presheaf. -/
noncomputable def presheafToSheafStalkIso (x : X) :
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙ stalk k x ≅
      TopCat.Presheaf.stalkFunctor _ x := by
  classical
  exact ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} k)).comp
    (stalkSkyscraperSheafAdjunction x)).leftAdjointUniq (skyscraperSheafForgetAdjunction x)

/-- The constant sheaf with the value `M`, as a functor of `M`. -/
noncomputable abbrev const (X : TopCat.{u}) : ModuleCat.{u} k ⥤ ModuleSheaf k X :=
  constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)

/-- The constant sheaf functor is left adjoint to the functor of the global sections. -/
noncomputable abbrev constAdj (X : TopCat.{u}) :
    const k X ⊣ (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (op ⊤) :=
  constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} k) isTerminalTop

instance : PreservesFiniteLimits (const k (TopCat.of S)) :=
  comp_preservesFiniteLimits (Functor.const (Opens S)ᵒᵖ)
    (presheafToSheaf (Opens.grothendieckTopology S) (ModuleCat.{u} k))

instance : PreservesColimitsOfSize.{u, u} (const k (TopCat.of S)) :=
  (constAdj k (TopCat.of S)).leftAdjoint_preservesColimits

instance : PreservesFiniteColimits (const k (TopCat.of S)) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

instance : (const k (TopCat.of S)).Additive := Functor.additive_of_preserves_binary_products _

/-- The stalks of a constant sheaf. -/
noncomputable def constStalkIso (x : X) : const k X ⋙ stalk k x ≅ 𝟭 _ := by
  classical
  have hx (M : ModuleCat.{u} k) : M = (skyscraperPresheaf x M).obj (op ⊤) :=
    (ite_eq_left (TopologicalSpace.Opens.mem_top x)).symm
  exact ((constAdj k X).comp
    (stalkSkyscraperSheafAdjunction x)).leftAdjointUniq
      (Adjunction.id.ofNatIsoRight (NatIso.ofComponents (fun M => eqToIso (hx M)) fun {M N} φ => by
        change φ ≫ eqToHom (hx N) = eqToHom (hx M) ≫
          (SkyscraperPresheafFunctor.map' x φ).app (op ⊤)
        refine Eq.trans ?_ (congrArg (eqToHom (hx M) ≫ ·)
          (dite_eq_left (TopologicalSpace.Opens.mem_top x)).symm)
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact (congrArg (· ≫ φ ≫ eqToHom (hx N)) (eqToHom_trans (hx M) (hx M).symm)).symm))

/-- The inverse image of a constant sheaf is a constant sheaf. -/
noncomputable def constPullbackIso (f : X ⟶ Y) : const k Y ⋙ pullback k f ≅ const k X :=
  ((constAdj k Y).comp
    (adj k f)).leftAdjointUniq
      (constAdj k X)

variable {k}

theorem hom_ext_stalk {F G : ModuleSheaf k X} {φ ψ : F ⟶ G}
    (h : ∀ x : X, (stalk k x).map φ = (stalk k x).map ψ) : φ = ψ := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  ext s
  refine TopCat.Presheaf.section_ext G _ _ _ fun x hx => ?_
  have h1 := ConcreteCategory.congr_hom (h x) (F.presheaf.germ U.unop x hx s)
  change (TopCat.Presheaf.stalkFunctor _ x).map φ.hom _ =
    (TopCat.Presheaf.stalkFunctor _ x).map ψ.hom _ at h1
  rwa [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply] at h1

theorem isIso_iff_stalk {F G : ModuleSheaf k X} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ x : X, IsIso ((stalk k x).map φ) :=
  TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso φ

theorem mono_iff_stalk {F G : ModuleSheaf k X} (φ : F ⟶ G) :
    Mono φ ↔ ∀ x : X, Mono ((stalk k x).map φ) :=
  TopCat.Presheaf.mono_iff_stalk_mono φ

theorem epi_iff_stalk {F G : ModuleSheaf k X} (φ : F ⟶ G) :
    Epi φ ↔ ∀ x : X, Epi ((stalk k x).map φ) := by
  have h := TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (ShortComplex.mk φ (0 : G ⟶ 0) (by simp))
  rw [ShortComplex.exact_iff_epi _ rfl] at h
  refine h.trans (forall_congr' fun x => ?_)
  exact ShortComplex.exact_iff_epi _ ((stalk k x).map_zero _ _)

theorem shortExact_iff_stalk (S : ShortComplex (ModuleSheaf k X)) :
    S.ShortExact ↔ ∀ x : X, (S.map (stalk k x)).ShortExact := by
  refine ⟨fun h x => h.map_of_exact _, fun h => ?_⟩
  have h1 := (mono_iff_stalk S.f).2 fun x => (h x).mono_f
  have h2 := (epi_iff_stalk S.g).2 fun x => (h x).epi_g
  exact ⟨(TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).2 fun x => (h x).exact⟩

theorem isZero_iff_stalk (F : ModuleSheaf k X) :
    IsZero F ↔ ∀ x : X, IsZero ((stalk k x).obj F) :=
  TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F

/-! ### The inverse image of extensions -/

/-- The inverse image `f^* : Extⁿ(F, G) → Extⁿ(f⁻¹ F, f⁻¹ G)`. -/
noncomputable def extPullback (f : X ⟶ Y) {F G : ModuleSheaf k Y} {n : ℕ} :
    Ext.{u} F G n →+ Ext.{u} ((pullback k f).obj F) ((pullback k f).obj G) n :=
  (pullback k f).mapExtAddHom F G n

theorem extPullback_apply (f : X ⟶ Y) {F G : ModuleSheaf k Y} {n : ℕ} (a : Ext.{u} F G n) :
    extPullback f a = a.mapExactFunctor (pullback k f) := rfl

theorem extPullback_mk₀ (f : X ⟶ Y) {F G : ModuleSheaf k Y} (φ : F ⟶ G) :
    extPullback f (Ext.mk₀ φ) = Ext.mk₀ ((pullback k f).map φ) :=
  Ext.mapExactFunctor_mk₀ _ φ

theorem extPullback_comp (f : X ⟶ Y) {F G H : ModuleSheaf k Y} {a b c : ℕ} (α : Ext.{u} F G a)
    (β : Ext.{u} G H b) (h : a + b = c) :
    extPullback f (α.comp β h) = (extPullback f α).comp (extPullback f β) h :=
  Ext.mapExactFunctor_comp _ α β h

theorem extPullback_extClass (f : X ⟶ Y) {S : ShortComplex (ModuleSheaf k Y)}
    (hS : S.ShortExact) :
    extPullback f hS.extClass = (hS.map_of_exact (pullback k f)).extClass :=
  Ext.mapExactFunctor_extClass _ hS

theorem isoRel_extPullback (f : X ⟶ Y) {F G F' G' : ModuleSheaf k Y} {n : ℕ} {a : Ext.{u} F G n}
    {a' : Ext.{u} F' G' n} (h : a.IsoRel a') : (extPullback f a).IsoRel (extPullback f a') :=
  h.mapExactFunctor (pullback k f)

theorem isoRel_extPullback_id {F G : ModuleSheaf k X} {n : ℕ} (a : Ext.{u} F G n) :
    (extPullback (𝟙 X) a).IsoRel a := by
  have h := Ext.isoRel_mapExactFunctor_of_natIso.{u, u} (pullbackId k X) a
  rwa [Ext.id_mapExactFunctor] at h

theorem isoRel_extPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) {F G : ModuleSheaf k Z} {n : ℕ}
    (a : Ext.{u} F G n) : (extPullback (f ≫ g) a).IsoRel (extPullback f (extPullback g a)) := by
  have h := Ext.isoRel_mapExactFunctor_of_natIso.{u, u} (pullbackComp k f g) a
  rwa [Ext.comp_mapExactFunctor] at h

theorem extPullback_comp_eq_zero_iff (f : X ⟶ Y) (g : Y ⟶ Z) {F G : ModuleSheaf k Z} {n : ℕ}
    (a : Ext.{u} F G n) : extPullback (f ≫ g) a = 0 ↔ extPullback f (extPullback g a) = 0 :=
  (isoRel_extPullback_comp f g a).eq_zero_iff

theorem bijective_extPullback_comp_iff (f : X ⟶ Y) (g : Y ⟶ Z) (F G : ModuleSheaf k Z) (n : ℕ) :
    Function.Bijective (extPullback (f ≫ g) : Ext.{u} F G n → _) ↔
      Function.Bijective fun a : Ext.{u} F G n => extPullback f (extPullback g a) := by
  have h : (fun a : Ext.{u} F G n => extPullback f (extPullback g a)) =
      Ext.congrIso ((pullbackComp k f g).app F) ((pullbackComp k f g).app G) ∘
        extPullback (f ≫ g) := by
    funext a
    have h := Ext.mapExactFunctor_eq_congrIso.{u, u} (pullbackComp k f g) a
    rwa [Ext.comp_mapExactFunctor] at h
  rw [h, Function.Bijective.of_comp_iff' (AddEquiv.bijective _)]

theorem bijective_extPullback_id (F G : ModuleSheaf k X) (n : ℕ) :
    Function.Bijective (extPullback (𝟙 X) : Ext.{u} F G n → _) := by
  have h : (extPullback (𝟙 X) : Ext.{u} F G n → _) =
      Ext.congrIso ((pullbackId k X).symm.app F) ((pullbackId k X).symm.app G) := by
    funext a
    have h := Ext.mapExactFunctor_eq_congrIso.{u, u} (pullbackId k X).symm a
    rwa [Ext.id_mapExactFunctor] at h
  rw [h]
  exact AddEquiv.bijective _

theorem injective_extPullback_of_comp_eq_id {i : X ⟶ Y} {q : Y ⟶ X} (h : i ≫ q = 𝟙 X)
    (F G : ModuleSheaf k X) (n : ℕ) :
    Function.Injective (extPullback q : Ext.{u} F G n → _) := by
  have h1 := bijective_extPullback_id F G n
  rw [← h, bijective_extPullback_comp_iff] at h1
  exact Function.Injective.of_comp (f := extPullback i) h1.1

theorem bijective_extPullback_of_isIso (f : X ⟶ Y) [IsIso f] (F G : ModuleSheaf k Y) (n : ℕ) :
    Function.Bijective (extPullback f : Ext.{u} F G n → _) := by
  have h1 := bijective_extPullback_id F G n
  rw [← IsIso.inv_hom_id f, bijective_extPullback_comp_iff] at h1
  have h2 := injective_extPullback_of_comp_eq_id (IsIso.hom_inv_id f)
    ((pullback k f).obj F) ((pullback k f).obj G) n
  refine ⟨injective_extPullback_of_comp_eq_id (IsIso.inv_hom_id f) F G n, fun b => ?_⟩
  obtain ⟨a, ha⟩ := h1.2 (extPullback (inv f) b)
  exact ⟨a, h2 ha⟩

theorem extPullback_congrIso (f : X ⟶ Y) {F G F' G' : ModuleSheaf k Y} (e : F ≅ F')
    (e' : G ≅ G') {n : ℕ} (a : Ext.{u} F G n) : extPullback f (Ext.congrIso e e' a) =
      Ext.congrIso ((pullback k f).mapIso e) ((pullback k f).mapIso e') (extPullback f a) := by
  rw [extPullback_apply, extPullback_apply, Ext.mapExactFunctor_congrIso]

theorem bijective_extPullback_congr (f : X ⟶ Y) {F G F' G' : ModuleSheaf k Y} (e : F ≅ F')
    (e' : G ≅ G') (n : ℕ) : Function.Bijective (extPullback f : Ext.{u} F G n → _) ↔
      Function.Bijective (extPullback f : Ext.{u} F' G' n → _) := by
  have h : (extPullback f : Ext.{u} F' G' n → _) ∘ Ext.congrIso e e' =
      Ext.congrIso ((pullback k f).mapIso e) ((pullback k f).mapIso e') ∘ extPullback f :=
    funext fun a => extPullback_congrIso f e e' a
  rw [← Function.Bijective.of_comp_iff _ (Ext.congrIso e e').bijective, h,
    Function.Bijective.of_comp_iff' (AddEquiv.bijective _)]

/-- The case of degree `0`. -/
theorem bijective_extPullback_zero_iff (f : X ⟶ Y) (F G : ModuleSheaf k Y) :
    Function.Bijective (extPullback f : Ext.{u} F G 0 → _) ↔
      Function.Bijective ((pullback k f).map : (F ⟶ G) → _) := by
  have h : (extPullback f : Ext.{u} F G 0 → _) ∘ Ext.homEquiv₀.symm =
      Ext.homEquiv₀.symm ∘ (pullback k f).map := funext fun φ => extPullback_mk₀ f φ
  rw [← Equiv.bijective_comp Ext.homEquiv₀.symm (extPullback f : Ext.{u} F G 0 → _), h,
    Equiv.comp_bijective]

/-! ### Constant coefficients -/

section Constant

/-- The canonical isomorphisms of the inverse images of the constant sheaves are compatible with
the composition of maps. -/
theorem constPullbackIso_comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (M : ModuleCat.{u} k) :
    (constPullbackIso k (f ≫ g)).app M = (pullbackComp k f g).app ((const k Z).obj M) ≪≫
      (pullback k f).mapIso ((constPullbackIso k g).app M) ≪≫ (constPullbackIso k f).app M :=
  Iso.ext (leftAdjointUniq_comp_app (constAdj k Z) (adj k g) (adj k f) (adj k (f ≫ g))
    (constAdj k Y) (constAdj k X) M).symm

/-- For the identity it is the isomorphism `id⁻¹ F = F`. -/
theorem constPullbackIso_id_app (M : ModuleCat.{u} k) :
    (constPullbackIso k (𝟙 X)).app M = (pullbackId k X).app ((const k X).obj M) :=
  Iso.ext (leftAdjointUniq_id_app (constAdj k X) (adj k (𝟙 X)) M).symm

variable (M N : ModuleCat.{u} k) (n : ℕ)

/-- **The inverse image `f^* : Extⁿ(M_Y, N_Y) → Extⁿ(M_X, N_X)` for the constant sheaves** with the
values `M` and `N`, with the canonical isomorphisms `f⁻¹ M_Y ≅ M_X`. -/
noncomputable def extConstPullback (f : X ⟶ Y) :
    Ext.{u} ((const k Y).obj M) ((const k Y).obj N) n →+
      Ext.{u} ((const k X).obj M) ((const k X).obj N) n :=
  (Ext.congrIsoHom ((constPullbackIso k f).app M) ((constPullbackIso k f).app N)).comp
    (extPullback f)

theorem extConstPullback_apply (f : X ⟶ Y)
    (a : Ext.{u} ((const k Y).obj M) ((const k Y).obj N) n) : extConstPullback M N n f a =
      Ext.congrIso ((constPullbackIso k f).app M) ((constPullbackIso k f).app N)
        (extPullback f a) := rfl

variable {M N n}

theorem extConstPullback_eq_zero_iff (f : X ⟶ Y)
    {a : Ext.{u} ((const k Y).obj M) ((const k Y).obj N) n} :
    extConstPullback M N n f a = 0 ↔ extPullback f a = 0 :=
  Ext.congrIso_eq_zero_iff _ _

theorem bijective_extConstPullback_iff (f : X ⟶ Y) :
    Function.Bijective (extConstPullback M N n f) ↔
      Function.Bijective
        (extPullback f : Ext.{u} ((const k Y).obj M) ((const k Y).obj N) n → _) :=
  Function.Bijective.of_comp_iff' (Ext.congrIso _ _).bijective _

theorem extConstPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Ext.{u} ((const k Z).obj M) ((const k Z).obj N) n) :
    extConstPullback M N n (f ≫ g) a = extConstPullback M N n f (extConstPullback M N n g a) := by
  have h := Ext.mapExactFunctor_eq_congrIso.{u, u} (pullbackComp k f g) a
  rw [Ext.comp_mapExactFunctor] at h
  rw [extConstPullback_apply, extConstPullback_apply, extConstPullback_apply, extPullback_congrIso,
    constPullbackIso_comp_app, constPullbackIso_comp_app, Ext.congrIso_trans, Ext.congrIso_trans]
  exact congrArg (fun x => Ext.congrIso _ _ (Ext.congrIso _ _ x)) h.symm

@[simp]
theorem extConstPullback_id (a : Ext.{u} ((const k X).obj M) ((const k X).obj N) n) :
    extConstPullback M N n (𝟙 X) a = a := by
  have h := Ext.mapExactFunctor_eq_congrIso.{u, u} (pullbackId k X) a
  rw [Ext.id_mapExactFunctor] at h
  rw [extConstPullback_apply, constPullbackIso_id_app, constPullbackIso_id_app]
  exact h.symm

end Constant

/-! ### Supports -/

variable (k) in
/-- The class of the sheaves whose stalks outside the subset `S` are zero. -/
def supportedOn (S : Set X) : ObjectProperty (ModuleSheaf k X) :=
  fun F => ∀ x ∉ S, IsZero ((stalk k x).obj F)

instance {S : Type u} [TopologicalSpace S] (A : Set (TopCat.of S)) :
    (supportedOn k A).IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, fun x _ => (stalk k x).map_isZero (isZero_zero _)⟩
  prop_of_mono f _ h x hx := (h x hx).of_mono ((stalk k x).map f)
  prop_of_epi f _ h x hx := (h x hx).of_epi ((stalk k x).map f)
  prop_X₂_of_shortExact hS h₁ h₃ x hx :=
    (hS.map_of_exact (stalk k x)).exact.isZero_of_both_zeros ((h₁ x hx).eq_of_src _ _)
      ((h₃ x hx).eq_of_tgt _ _)

theorem supportedOn_mono {S T : Set X} (h : S ⊆ T) : supportedOn k S ≤ supportedOn k T :=
  fun _ hF x hx => hF x fun hS => hx (h hS)

theorem supportedOn_pullback (f : X ⟶ Y) {S : Set Y} {F : ModuleSheaf k Y}
    (hF : supportedOn k S F) : supportedOn k (f ⁻¹' S) ((pullback k f).obj F) :=
  fun x hx => (hF (f x) hx).of_iso ((pullbackStalkIso k f x).app F)

theorem isIso_stalk_pullback_map_iff (f : X ⟶ Y) (x : X) {F G : ModuleSheaf k Y} (φ : F ⟶ G) :
    IsIso ((stalk k x).map ((pullback k f).map φ)) ↔ IsIso ((stalk k (f x)).map φ) :=
  NatIso.isIso_map_iff (pullbackStalkIso k f x) φ

/-- The counit `f⁻¹ f_* K ⟶ K` on stalks, in terms of the map `(f_* K)_{f x} ⟶ K_x`. -/
theorem pullbackStalkIso_inv_comp_stalk_counit (f : X ⟶ Y) (K : ModuleSheaf k X) (x : X) :
    (pullbackStalkIso k f x).inv.app ((pushforward k f).obj K) ≫
      (stalk k x).map ((adj k f).counit.app K) = K.presheaf.stalkPushforward _ f x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
  refine (germ_pullbackStalkIso_inv_assoc k f x ((pushforward k f).obj K) hU _).trans ?_
  refine (congrArg (((adj k f).unit.app ((pushforward k f).obj K)).hom.app (op U) ≫ ·)
    (TopCat.Presheaf.stalkFunctor_map_germ (X := X) ((Opens.map f).obj U) x hU
      ((adj k f).counit.app K).hom)).trans ?_
  refine Eq.trans ?_ (TopCat.Presheaf.stalkPushforward_germ _ f K.presheaf U x hU).symm
  have h := congrArg (fun φ => φ.hom.app (op U)) ((adj k f).right_triangle_components K)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ K.presheaf.germ ((Opens.map f).obj U) x hU) h).trans (Category.id_comp _)

/-- `i⁻¹ i_* K = K` if `Z` has the topology induced from `X`. -/
theorem isIso_counit_app_of_isInducing {i : Z ⟶ X} (hi : IsInducing i) (K : ModuleSheaf k Z) :
    IsIso ((adj k i).counit.app K) := by
  rw [isIso_iff_stalk]
  intro z
  have h2 : IsIso ((pullbackStalkIso k i z).inv.app ((pushforward k i).obj K) ≫
      (stalk k z).map ((adj k i).counit.app K)) := by
    rw [pullbackStalkIso_inv_comp_stalk_counit]
    exact TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (ModuleCat.{u} k) hi K.presheaf z
  exact IsIso.of_isIso_comp_left ((pullbackStalkIso k i z).inv.app ((pushforward k i).obj K)) _

/-! ### Closed embeddings -/

section Closed

variable {i : Z ⟶ X}

theorem supportedOn_pushforward (hi : IsClosedEmbedding i) (K : ModuleSheaf k Z) :
    supportedOn k (Set.range i) ((pushforward k i).obj K) := by
  intro x hx
  have h : Subsingleton ((stalk k x).obj ((pushforward k i).obj K)) := by
    refine subsingleton_of_forall_eq 0 fun t => ?_
    obtain ⟨U, hU, s, rfl⟩ := ((pushforward k i).obj K).presheaf.exists_germ_eq t
    let V : Opens X := ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩ ⊓ U
    have he : (Opens.map i).obj V = ⊥ := eq_bot_iff.2 fun z hz => (hz.1 ⟨z, rfl⟩).elim
    have h0 : Subsingleton (((pushforward k i).obj K).obj.obj (op V)) :=
      ModuleCat.subsingleton_of_isZero (K.isTerminalOfEqEmpty he).isZero
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE inf_le_right : V ⟶ U) x ⟨hx, hU⟩]
    refine (congrArg _ (h0.elim _ 0)).trans (map_zero _)
  exact ModuleCat.isZero_of_subsingleton _

private theorem preservesEpimorphisms_pushforward (hi : IsClosedEmbedding i) :
    (pushforward k i).PreservesEpimorphisms := by
  constructor
  intro F G f hf
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi] at hf ⊢
  rw [TopCat.Presheaf.isLocallySurjective_iff] at hf ⊢
  intro V t y hy
  by_cases h : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨W, hW, ⟨s, hs⟩, hx⟩ := hf ((Opens.map i).obj V) t x hy
    obtain ⟨W', hW', hWW⟩ := hi.isInducing.isOpen_iff.1 W.isOpen
    have hle : (Opens.map i).obj (⟨W', hW'⟩ ⊓ V) ≤ W := fun z hz => (Set.ext_iff.1 hWW z).1 hz.1
    refine ⟨⟨W', hW'⟩ ⊓ V, inf_le_right, ⟨F.obj.map (homOfLE hle).op s, ?_⟩,
      ⟨(Set.ext_iff.1 hWW x).2 hx, hy⟩⟩
    change f.hom.app _ (F.obj.map (homOfLE hle).op s) = G.obj.map _ t
    rw [← ConcreteCategory.comp_apply, f.hom.naturality, ConcreteCategory.comp_apply, hs]
    change (G.obj.map _ ≫ G.obj.map _) t = _
    rw [← G.obj.map_comp]
    rfl
  · refine ⟨⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩ ⊓ V, inf_le_right, ⟨0, ?_⟩, ⟨h, hy⟩⟩
    have he : (Opens.map i).obj (⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩ ⊓ V) = ⊥ :=
      eq_bot_iff.2 fun z hz => (hz.1 ⟨z, rfl⟩).elim
    exact (ModuleCat.subsingleton_of_isZero (G.isTerminalOfEqEmpty he).isZero).elim _ _

variable (k) in
/-- **The direct image under a closed embedding is exact.** -/
theorem preservesFiniteColimits_pushforward (hi : IsClosedEmbedding i) :
    PreservesFiniteColimits (pushforward k i) := by
  have := preservesEpimorphisms_pushforward (k := k) hi
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS => ?_
  have := hS.epi_g
  exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (pushforward k i)).1
    inferInstance S hS).1, inferInstance⟩

/-- `i⁻¹ i_* K = K`. By `pullbackStalkIso` this gives the stalks of `i_* K` at the points of `Z`. -/
theorem isIso_counit_app (hi : IsClosedEmbedding i) (K : ModuleSheaf k Z) :
    IsIso ((adj k i).counit.app K) :=
  isIso_counit_app_of_isInducing hi.isInducing K

theorem isIso_pullback_map_unit_app (hi : IsClosedEmbedding i) (G : ModuleSheaf k X) :
    IsIso ((pullback k i).map ((adj k i).unit.app G)) := by
  have := isIso_counit_app hi ((pullback k i).obj G)
  have h := (adj k i).left_triangle_components G
  have h1 : IsIso ((pullback k i).map ((adj k i).unit.app G) ≫
      (adj k i).counit.app ((pullback k i).obj G)) := by rw [h]; exact IsIso.id _
  exact IsIso.of_isIso_comp_right _ ((adj k i).counit.app ((pullback k i).obj G))

theorem isIso_stalk_unit_app (hi : IsClosedEmbedding i) (G : ModuleSheaf k X) (z : Z) :
    IsIso ((stalk k (i z)).map ((adj k i).unit.app G)) := by
  have := isIso_pullback_map_unit_app hi G
  exact (isIso_stalk_pullback_map_iff i z _).1 inferInstance

theorem isIso_unit_app (hi : IsClosedEmbedding i) {G : ModuleSheaf k X}
    (hG : supportedOn k (Set.range i) G) : IsIso ((adj k i).unit.app G) := by
  rw [isIso_iff_stalk]
  intro x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    exact isIso_stalk_unit_app hi G z
  · exact (hG x hx).isIso (supportedOn_pushforward hi _ x hx) _

/-- **Extensions and closed subsets**: if the sheaf `G` is zero outside the closed subset `Z`, then
`Extⁿ(F, G)` is the group of the extensions of the restrictions to `Z`. -/
theorem bijective_extPullback_of_isClosedEmbedding (hi : IsClosedEmbedding i)
    (F : ModuleSheaf k X) {G : ModuleSheaf k X} (hG : supportedOn k (Set.range i) G) (n : ℕ) :
    Function.Bijective (extPullback i : Ext.{u} F G n → _) := by
  have := preservesFiniteColimits_pushforward k hi
  have := isIso_unit_app hi hG
  let e := (adj k i).extEquiv (X := F) (Y := (pullback k i).obj G) (n := n)
  have h (a : Ext.{u} F G n) : e (extPullback i a) =
      a.comp (Ext.mk₀ ((adj k i).unit.app G)) (add_zero n) := by
    have h1 := Ext.mapExactFunctor_comp_mk₀_natTransApp a (adj k i).unit
    rw [Ext.id_mapExactFunctor, Ext.comp_mapExactFunctor] at h1
    exact ((adj k i).extEquiv_apply _).trans h1.symm
  rw [← Function.Bijective.of_comp_iff' e.bijective]
  have h2 : e ∘ (extPullback i : Ext.{u} F G n → _) =
      Ext.congrIso (Iso.refl F) (asIso ((adj k i).unit.app G)) := by
    funext a
    exact (h a).trans (by simp [Ext.congrIso_apply])
  rw [h2]
  exact AddEquiv.bijective _

/-- `Extⁿ(F, G) = 0` if `F` is zero on the closed subset `S` and `G` is zero outside `S`. In the
other order this is false, see `Geomlib/Sheaves/ClosedRestrictionExamples.lean`. -/
theorem ext_eq_zero_of_supportedOn {S : Set X} (hS : IsClosed S) {F G : ModuleSheaf k X}
    (hF : supportedOn k Sᶜ F) (hG : supportedOn k S G) {n : ℕ} (a : Ext.{u} F G n) : a = 0 := by
  let i : TopCat.of S ⟶ X := TopCat.ofHom ⟨Subtype.val, by fun_prop⟩
  have hi : IsClosedEmbedding i := hS.isClosedEmbedding_subtypeVal
  have hr : Set.range i = S := Subtype.range_val
  refine (bijective_extPullback_of_isClosedEmbedding hi F (by rwa [hr]) n).1 ?_
  have h0 : IsZero ((pullback k i).obj F) := (isZero_iff_stalk _).2 fun z =>
    (hF z.1 fun h => h z.2).of_iso ((pullbackStalkIso k i z).app F)
  rw [map_zero, ← Ext.mk₀_id_comp (extPullback i a), h0.eq_of_src (𝟙 _) 0, Ext.mk₀_zero,
    Ext.zero_comp]

end Closed

end ModuleSheaf

/-! ### Linearity -/

namespace CategoryTheory.Adjunction

variable (R : Type w) [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] {F : C ⥤ D} {G : D ⥤ C}

theorem left_adjoint_linear (adj : F ⊣ G) [G.Linear R] : F.Linear R where
  map_smul f r := (adj.homEquiv _ _).injective (by simp [homEquiv_unit])

theorem right_adjoint_linear (adj : F ⊣ G) [F.Linear R] : G.Linear R where
  map_smul f r := (adj.homEquiv _ _).symm.injective (by simp [homEquiv_counit])

end CategoryTheory.Adjunction

namespace ModuleSheaf

variable (k : Type u) [CommRing k] {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
  (f : TopCat.of S ⟶ TopCat.of T)

noncomputable instance : Linear k (ModuleSheaf k (TopCat.of S)) :=
  Linear.fullSubcategory (C := TopCat.Presheaf (ModuleCat.{u} k) (TopCat.of S)) _

instance : (pushforward k f).Linear k where
  map_smul _ _ := rfl

instance : (pullback k f).Linear k := (adj k f).left_adjoint_linear k

instance : (const k (TopCat.of S)).Linear k := by
  have : ((sheafSections (Opens.grothendieckTopology (TopCat.of S)) (ModuleCat.{u} k)).obj
    (op ⊤)).Linear k := ⟨fun _ _ => rfl⟩
  exact (constAdj k (TopCat.of S)).left_adjoint_linear k

instance (x : TopCat.of S) : (stalk k x).Linear k where
  map_smul {F G} φ r := by
    refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
    refine (TopCat.Presheaf.stalkFunctor_map_germ U x hU (r • φ).hom).trans ?_
    refine Eq.trans ?_ (Linear.comp_smul _ _ _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (r • ·)
      (TopCat.Presheaf.stalkFunctor_map_germ U x hU φ.hom)).symm
    exact Linear.smul_comp _ _ _ _ _ _

end ModuleSheaf
