/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.CocycleClass
import Geomlib.Sheaves.LocalFamilyResolution
import Geomlib.Sheaves.ShiftedEndRing

/-!
# The class of a local map in the derived category

A family `X` of graded modules with a local differential has an object `derivedObject X` of the
derived category of diagrams, the class of its resolution. For a complex of diagrams this is the
complex itself. A closed local map `f` of degree `n` from `X` to `Y` has a class
`derivedObject X ⟶ (derivedObject Y)⟦n⟧`. The composition of local maps gives the composition of the
classes, without a sign.

## Main definitions

* `FaceDiagram.LocalFamily.derivedObject X`, with the isomorphism
  `FaceDiagram.LocalFamily.derivedObjectIso M` for a complex of diagrams `M`.
* `FaceDiagram.LocalFamily.homClass X Y n`: the class of the closed local maps of degree `n`.
* `FaceDiagram.LocalFamily.endClass X`: the class of the closed local endomorphisms, as a
  homomorphism of algebras.
* `FaceDiagram.LocalFamily.isoOfHomotopyEquiv`: the isomorphism of a homotopy equivalence.
* `FaceDiagram.LocalFamily.ofHom φ`: a morphism of complexes of diagrams, as a closed local map.

## Main results

* `FaceDiagram.LocalFamily.homClass_comp`: the class is multiplicative.
* `FaceDiagram.LocalFamily.homClass_eq_zero`: the boundaries have the class zero.
* `FaceDiagram.LocalFamily.homClass_eq_hom`, `FaceDiagram.LocalFamily.homClass_eq_inv`,
  `FaceDiagram.LocalFamily.congr_homClass`: the two maps of a homotopy equivalence are classes that
  are inverse to each other, and conjugation with them transports the classes of endomorphisms.
* `FaceDiagram.LocalFamily.homClass_ofHom`: the class of a morphism of complexes is the morphism.
-/

open CategoryTheory LinearMap Finset DirectSum

universe v u

namespace FaceDiagram

variable {ι : Type u} [LinearOrder ι] {S : Set (Finset ι)} [S.OrdConnected] {R : Type u}
  [CommRing R]

namespace LocalFamily

variable {X Y Z : LocalFamily S R} {n : ℤ}

/-! ### Local maps as cochains of the resolutions -/

section Cochains

open CochainComplex

/-- The composition with a local map of degree `n`, between the terms of the resolutions. -/
noncomputable def postHom (f : localHom X Y n) (p q : ℤ) (h : p + n = q) :
    resolutionX X p ⟶ resolutionX Y q where
  app L := ModuleCat.ofHom ((LinearMap.compRight R f.1).restrict
    fun _ hg => comp_mem_localHom h f.2 hg)

variable (X Y n) in
/-- A local map of degree `n` gives a cochain of degree `n` between the resolutions, by
composition. -/
noncomputable def postCochain :
    localHom X Y n →ₗ[R] HomComplex.Cochain X.resolution Y.resolution n where
  toFun f := .mk (postHom f)
  map_add' f g := by
    ext p q h L x
    exact Subtype.ext (LinearMap.add_comp x.1 g.1 f.1)
  map_smul' c f := by
    ext p q h L x
    exact Subtype.ext (LinearMap.smul_comp c f.1 x.1)

theorem postCochain_v_app_apply (f : localHom X Y n) {p q : ℤ} (h : p + n = q) (L : S)
    (x : localHom (ofDiagram (corep R L)) X p) :
    ((postCochain X Y n f).v p q h).app L x =
      (⟨f.1 ∘ₗ x.1, comp_mem_localHom h f.2 x.2⟩ : localHom (ofDiagram (corep R L)) Y q) :=
  rfl

/-- The differential of the cochain of `f` is the cochain of `[D, f]`. -/
theorem δ_postCochain {m : ℤ} (h : n + 1 = m) (f : localHom X Y n) :
    HomComplex.δ n m (postCochain X Y n f) = postCochain X Y m ⟨_, bracket_mem_localHom h f.2⟩ := by
  ext p q hpq L x
  rw [HomComplex.δ_v n m h _ p q hpq (q - 1) (p + 1) rfl rfl, resolution_d rfl,
    resolution_d (sub_add_cancel q 1)]
  refine Subtype.ext ?_
  subst h
  refine Eq.trans ?_ (eq_sub_of_add_eq
    (bracket_comp (show p + n = q - 1 by omega) f.1
      (show localHom (ofDiagram (corep R L)) X p from x).1).symm).symm
  rw [Int.negOnePow_succ, Units.neg_smul, ← sub_eq_add_neg]
  rfl

theorem postCochain_comp {a b c : ℤ} (h : a + b = c) (g : localHom Y Z b) (f : localHom X Y a) :
    postCochain X Z c ⟨g.1 ∘ₗ f.1, comp_mem_localHom h g.2 f.2⟩ =
      (postCochain X Y a f).comp (postCochain Y Z b g) h := by
  ext p q hpq L x
  rw [HomComplex.Cochain.comp_v _ _ h p _ q rfl (by omega)]
  rfl

/-- A closed local map, as a local map. -/
private def closedIncl : closedHom X Y n →ₗ[R] localHom X Y n :=
  Submodule.inclusion inf_le_left

variable (X Y n) in
/-- A closed local map gives a cocycle. -/
noncomputable def postCocycle :
    closedHom X Y n →ₗ[R] HomComplex.Cocycle X.resolution Y.resolution n where
  toFun f := .mk (postCochain X Y n (closedIncl f)) (n + 1) rfl (by
    rw [δ_postCochain rfl]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
    exact f.2.2)
  map_add' f g := Subtype.ext ((congrArg _ (map_add closedIncl f g)).trans (map_add _ _ _))
  map_smul' c f := Subtype.ext ((congrArg _ (map_smul closedIncl c f)).trans (map_smul _ _ _))

theorem postCocycle_comp {a b c : ℤ} (h : a + b = c) (g : closedHom Y Z b)
    (f : closedHom X Y a) : postCocycle X Z c ⟨g.1 ∘ₗ f.1, comp_mem_closedHom h g.2 f.2⟩ =
      (postCocycle X Y a f).comp (postCocycle Y Z b g) h :=
  Subtype.ext (postCochain_comp h (closedIncl g) (closedIncl f))

/-- The cocycle of a boundary is a coboundary. -/
theorem postCocycle_mem_coboundaries {f : closedHom X Y n} (h : f.1 ∈ boundaryHom X Y n) :
    postCocycle X Y n f ∈ HomComplex.coboundaries X.resolution Y.resolution n := by
  obtain ⟨g, hg, hgf⟩ := (mem_boundaryHom_iff (sub_add_cancel n 1)).1 h
  refine (HomComplex.mem_coboundaries_iff _ (n - 1) (sub_add_cancel n 1)).2
    ⟨postCochain X Y (n - 1) ⟨g, hg⟩, ?_⟩
  exact (δ_postCochain (sub_add_cancel n 1) ⟨g, hg⟩).trans (congrArg _ (Subtype.ext hgf))

/-- A closed local map of degree `0` gives a morphism between the resolutions. -/
noncomputable def resolutionMap (f : closedHom X Y 0) : X.resolution ⟶ Y.resolution where
  f p := postHom (closedIncl f) p p (add_zero p)
  comm' p q (hpq : p + 1 = q) := by
    subst hpq
    have h1 := congrArg (fun z => HomComplex.Cochain.v z p (p + 1) rfl)
      (HomComplex.Cocycle.δ_eq_zero (postCocycle X Y 0 f) 1)
    exact sub_eq_zero.1 ((HomComplex.δ_zero_cochain_v _ p (p + 1) rfl).symm.trans h1)

theorem resolutionMap_f_app_apply (f : closedHom X Y 0) (p : ℤ) (L : S)
    (x : localHom (ofDiagram (corep R L)) X p) : ((resolutionMap f).f p).app L x =
      (⟨f.1 ∘ₗ x.1, comp_mem_localHom (add_zero p) f.2.1 x.2⟩ :
        localHom (ofDiagram (corep R L)) Y p) :=
  rfl

theorem resolutionMap_comp (g : closedHom Y Z 0) (f : closedHom X Y 0) :
    resolutionMap f ≫ resolutionMap g =
      resolutionMap ⟨g.1 ∘ₗ f.1, comp_mem_closedHom (add_zero 0) g.2 f.2⟩ := by
  ext p L x
  rfl

theorem postCocycle_zero (f : closedHom X Y 0) :
    postCocycle X Y 0 f = HomComplex.Cocycle.ofHom (resolutionMap f) := by
  ext p
  rfl

end Cochains

/-! ### Morphisms of complexes of diagrams -/

section OfHom

variable {M M' : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ}

/-- A morphism of complexes of diagrams, as a closed local map. -/
noncomputable def ofHom (φ : M ⟶ M') : closedHom (ofComplex M) (ofComplex M') 0 :=
  ⟨cochainMap (Functor.whiskerRight
    ((HomologicalComplex.complexOfFunctorsToFunctorToComplex).map φ) prodFunctor),
    mem_closedHom_zero ⟨isLocal_cochainMap _, hasDegree_cochainMap_prodFunctor _⟩
      (cochainMap_comp_totalCobd_prodD _)⟩

theorem ofHom_apply (φ : M ⟶ M') (x : (ofComplex M).Total) (I : S) (q : ℤ) :
    ((ofHom φ).1 x I : ∀ q, (M'.X q).obj I) q =
      (φ.f q).app I ((x I : ∀ q, (M.X q).obj I) q) :=
  rfl

theorem ofHom_comp_complexIncl (φ : M ⟶ M') (p : ℤ) :
    (ofHom φ).1 ∘ₗ complexIncl M p = complexIncl M' p ∘ₗ cochainMap (φ.f p) := by
  refine LinearMap.ext fun x => funext fun I => funext fun q => ?_
  refine (ofHom_apply φ (complexIncl M p x) I q).trans ?_
  by_cases hq : q = p
  · subst hq
    refine (congrArg _ (complexIncl_apply_self q x I)).trans ((map_zsmul _ _ _).trans ?_)
    exact (complexIncl_apply_self q (cochainMap (φ.f q) x) I).symm
  · refine (congrArg _ (complexIncl_apply_of_ne hq x I)).trans ((map_zero _).trans ?_)
    exact (complexIncl_apply_of_ne hq (cochainMap (φ.f p) x) I).symm

/-- The comparison with the resolution is natural. -/
theorem resolutionι_naturality (φ : M ⟶ M') :
    resolutionι M ≫ resolutionMap (ofHom φ) = φ ≫ resolutionι M' := by
  ext p L m
  refine Subtype.ext ?_
  refine Eq.trans ?_ (congrArg (fun ψ => complexIncl M' p ∘ₗ cochainMap ψ)
    (corepHom_comp m (φ.f p)))
  exact congrArg (· ∘ₗ cochainMap (corepHom L m)) (ofHom_comp_complexIncl φ p)

end OfHom

/-! ### The derived category -/

section Derived

variable [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)]

variable (X) in
/-- **The object of the derived category** of a family with a local differential. -/
noncomputable def derivedObject : DerivedCategory (S ⥤ ModuleCat.{u} R) :=
  DerivedCategory.Q.obj X.resolution

/-- For a complex of diagrams this is the complex itself. -/
noncomputable def derivedObjectIso [Finite S] (M : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ) :
    DerivedCategory.Q.obj M ≅ (ofComplex M).derivedObject :=
  (asIso (DerivedCategory.Q.map (resolutionι M)) :
    DerivedCategory.Q.obj M ≅ DerivedCategory.Q.obj (ofComplex M).resolution)

variable (X Y n) in
/-- **The class of a closed local map** of degree `n`, for all families `X` and `Y`.

The submodules of the gradings of `X` need not span the modules. If they do not, a closed local map
of degree `n` that is not zero can vanish at all elements that have a degree; its class is then
zero, see `FaceDiagram.LocalFamily.homClass_eq_zero_of_forall_mem`. -/
noncomputable def homClass :
    closedHom X Y n →ₗ[R] ShiftedHom X.derivedObject Y.derivedObject n where
  toFun f := (postCocycle X Y n f).derivedClass
  map_add' f g := (congrArg _ (map_add (postCocycle X Y n) f g)).trans
    (CochainComplex.HomComplex.Cocycle.derivedClass_add _ _)
  map_smul' c f := (congrArg _ (map_smul (postCocycle X Y n) c f)).trans
    (CochainComplex.HomComplex.Cocycle.derivedClass_smul _ _)

/-- **The class is multiplicative.** On the left is the composition `g ∘ f` of linear maps, on the
right the composition "first `f`, then `g`" of shifted morphisms. No sign occurs: the signs are in
the condition `D f = (-1) ^ a f D`. -/
theorem homClass_comp {a b c : ℤ} (h : b + a = c) (g : closedHom Y Z b) (f : closedHom X Y a) :
    homClass X Z c ⟨g.1 ∘ₗ f.1, comp_mem_closedHom ((add_comm a b).trans h) g.2 f.2⟩ =
      (homClass X Y a f).comp (homClass Y Z b g) h :=
  (congrArg _ (postCocycle_comp ((add_comm a b).trans h) g f)).trans
    (CochainComplex.HomComplex.Cocycle.derivedClass_comp _ _ _)

/-- The boundaries have the class zero, for all families. -/
theorem homClass_eq_zero {f : closedHom X Y n} (h : f.1 ∈ boundaryHom X Y n) :
    homClass X Y n f = 0 :=
  CochainComplex.HomComplex.Cocycle.derivedClass_eq_zero (postCocycle_mem_coboundaries h)

/-- A closed local map that vanishes at all elements that have a degree has the class zero. This is
not trivial if the submodules of the gradings do not span the modules. -/
theorem homClass_eq_zero_of_forall_mem [Finite S] {f : closedHom X Y n}
    (h : ∀ q, ∀ x ∈ X.totalGrading q, f.1 x = 0) : homClass X Y n f = 0 := by
  classical
  have := Fintype.ofFinite S
  have h1 {L : S} {p : ℤ} (x : localHom (ofDiagram (corep R L)) X p) : f.1 ∘ₗ x.1 = 0 := by
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.comp_apply, ← Finset.univ_sum_single y, map_sum, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun I _ => h (dim I.1 + p) _ (x.2.2 _ _ ?_)
    exact mem_cochains_iff.2 fun J hJ =>
      Pi.single_eq_of_ne (fun h' => hJ (congrArg (fun J : S => dim J.1) h')) _
  have h2 : postCocycle X Y n f = 0 := by
    refine Subtype.ext ?_
    ext p q hpq L x
    exact Subtype.ext (h1 x)
  refine (congrArg _ h2).trans (CochainComplex.HomComplex.Cocycle.derivedClass_eq_zero ?_)
  exact AddSubgroup.zero_mem _

/-- Two closed local maps whose difference is a boundary have the same class. -/
theorem homClass_eq_of_sub_mem {f g : closedHom X Y n} (h : f.1 - g.1 ∈ boundaryHom X Y n) :
    homClass X Y n f = homClass X Y n g :=
  sub_eq_zero.1 ((map_sub _ f g).symm.trans (homClass_eq_zero h))

/-- The class of a closed local map of degree `0` is the class of a morphism of complexes. -/
theorem homClass_zero (f : closedHom X Y 0) : homClass X Y 0 f =
    ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map (resolutionMap f)) :=
  (congrArg _ (postCocycle_zero f)).trans (CochainComplex.HomComplex.Cocycle.derivedClass_ofHom _)

theorem homClass_id : homClass X X 0 ⟨LinearMap.id, id_mem_closedHom⟩ =
    ShiftedHom.mk₀ 0 rfl (𝟙 X.derivedObject) := by
  rw [homClass_zero]
  exact congrArg _ (DerivedCategory.Q.map_id X.resolution)

/-! ### The endomorphisms -/

private theorem of_homClass_mul {a b : ℤ} (g : closedEnd X b) (f : closedEnd X a) :
    ShiftedEnd.of (homClass X X (b + a) ⟨g.1 * f.1, SetLike.mul_mem_graded g.2 f.2⟩) =
      ShiftedEnd.of (homClass X X b g) * ShiftedEnd.of (homClass X X a f) :=
  (congrArg ShiftedEnd.of (homClass_comp rfl g f)).trans (ShiftedEnd.of_mul_of _ _ rfl).symm

variable (X) in
/-- The class of the endomorphisms, as a homomorphism of graded algebras. -/
noncomputable def endClass : (⨁ n, closedEnd X n) →ₐ[R] ShiftedEnd X.derivedObject :=
  DirectSum.toAlgebra R (closedEnd X ·)
    (fun n => DirectSum.lof R ℤ (fun n => ShiftedHom X.derivedObject X.derivedObject n) n ∘ₗ
      homClass X X n)
    (congrArg ShiftedEnd.of homClass_id) of_homClass_mul

theorem endClass_of (f : closedHom X X n) : endClass X (DirectSum.of (closedEnd X ·) n f) =
    ShiftedEnd.of (homClass X X n f) :=
  DirectSum.toSemiring_of (fun n => (DirectSum.lof R ℤ
    (fun n => ShiftedHom X.derivedObject X.derivedObject n) n ∘ₗ homClass X X n).toAddMonoidHom)
    (congrArg ShiftedEnd.of homClass_id) of_homClass_mul n f

/-- The elements of the ideal of the boundaries have the class zero. -/
theorem endClass_eq_zero {x : ⨁ n, closedEnd X n} (h : x ∈ boundaryIdeal X) : endClass X x = 0 := by
  classical
  rw [← DirectSum.sum_support_of x, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [endClass_of, homClass_eq_zero (h n), map_zero]

/-! ### Homotopy equivalences -/

section Homotopy

variable {f : X.Total →ₗ[R] Y.Total} {g : Y.Total →ₗ[R] X.Total} {k : Module.End R X.Total}
  {k' : Module.End R Y.Total}

private theorem map_resolutionMap_comp (hf : f ∈ closedHom X Y 0) (hg : g ∈ closedHom Y X 0)
    (h : LinearMap.id - g ∘ₗ f ∈ boundaryHom X X 0) :
    DerivedCategory.Q.map (resolutionMap ⟨f, hf⟩) ≫ DerivedCategory.Q.map (resolutionMap ⟨g, hg⟩) =
      𝟙 (DerivedCategory.Q.obj X.resolution) := by
  refine (ShiftedHom.homEquiv (0 : ℤ) rfl).injective ?_
  refine (ShiftedHom.mk₀_comp_mk₀ _ _ (add_zero 0) rfl rfl).symm.trans ?_
  have h1 := homClass_comp (add_zero 0) ⟨g, hg⟩ ⟨f, hf⟩
  rw [homClass_zero ⟨f, hf⟩, homClass_zero ⟨g, hg⟩, ← homClass_eq_of_sub_mem (f :=
    ⟨LinearMap.id, id_mem_closedHom⟩) (g := ⟨g ∘ₗ f, _⟩) h, homClass_id] at h1
  exact h1.symm

/-- **A homotopy equivalence gives an isomorphism in the derived category.** The isomorphism belongs
to `f` and its inverse to `g`, see `FaceDiagram.LocalFamily.homClass_eq_hom` and
`FaceDiagram.LocalFamily.homClass_eq_inv`. -/
noncomputable def isoOfHomotopyEquiv (h : IsHomotopyEquiv X.D Y.D f g k k')
    (hf : f ∈ localHom X Y 0) (hg : g ∈ localHom Y X 0) (hk : k ∈ localHom X X (-1))
    (hk' : k' ∈ localHom Y Y (-1)) : X.derivedObject ≅ Y.derivedObject where
  hom := DerivedCategory.Q.map (resolutionMap ⟨f, mem_closedHom_zero hf h.comm⟩)
  inv := DerivedCategory.Q.map (resolutionMap ⟨g, mem_closedHom_zero hg h.comm'⟩)
  hom_inv_id := map_resolutionMap_comp _ _ (h.one_sub_mem_boundaryHom hk)
  inv_hom_id := map_resolutionMap_comp _ _ (h.symm.one_sub_mem_boundaryHom hk')

variable (h : IsHomotopyEquiv X.D Y.D f g k k') (hf : f ∈ localHom X Y 0)
  (hg : g ∈ localHom Y X 0) (hk : k ∈ localHom X X (-1)) (hk' : k' ∈ localHom Y Y (-1))

theorem homClass_eq_hom : homClass X Y 0 ⟨f, mem_closedHom_zero hf h.comm⟩ =
    ShiftedHom.mk₀ 0 rfl (isoOfHomotopyEquiv h hf hg hk hk').hom :=
  homClass_zero _

theorem homClass_eq_inv : homClass Y X 0 ⟨g, mem_closedHom_zero hg h.comm'⟩ =
    ShiftedHom.mk₀ 0 rfl (isoOfHomotopyEquiv h hf hg hk hk').inv :=
  homClass_zero _

/-- **The transport of an endomorphism.** The isomorphism of the rings of shifted endomorphisms maps
the class of the endomorphism `g e f` of `X` to the class of the endomorphism `e` of `Y`. -/
theorem congr_homClass (e : closedHom Y Y n) :
    ShiftedEnd.congr (isoOfHomotopyEquiv h hf hg hk hk') (.of (homClass X X n ⟨g ∘ₗ e.1 ∘ₗ f,
      comp_mem_closedHom (add_zero n) (mem_closedHom_zero hg h.comm')
        (comp_mem_closedHom (zero_add n) e.2 (mem_closedHom_zero hf h.comm))⟩)) =
      .of (homClass Y Y n e) := by
  rw [ShiftedEnd.congr_of, homClass_comp (zero_add n) ⟨g, mem_closedHom_zero hg h.comm'⟩
    ⟨e.1 ∘ₗ f, comp_mem_closedHom (zero_add n) e.2 (mem_closedHom_zero hf h.comm)⟩,
    homClass_comp (add_zero n) e ⟨f, mem_closedHom_zero hf h.comm⟩,
    homClass_eq_hom h hf hg hk hk', homClass_eq_inv h hf hg hk hk', ShiftedHom.mk₀_comp,
    ShiftedHom.comp_mk₀]
  simp [← Functor.map_comp]

theorem HomotopyEquivalent.nonempty_iso (h : HomotopyEquivalent X Y) :
    Nonempty (X.derivedObject ≅ Y.derivedObject) :=
  let ⟨_, hf, _, hg, _, hk, _, hk', h⟩ := h
  ⟨isoOfHomotopyEquiv h hf hg hk hk'⟩

end Homotopy

/-! ### Morphisms of complexes of diagrams -/

/-- **The class of a morphism** `φ` **of complexes is** `Q(φ)`. -/
theorem homClass_ofHom [Finite S] {M M' : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ} (φ : M ⟶ M') :
    homClass (ofComplex M) (ofComplex M') 0 (ofHom φ) = ShiftedHom.mk₀ 0 rfl
      ((derivedObjectIso M).inv ≫ DerivedCategory.Q.map φ ≫ (derivedObjectIso M').hom) := by
  rw [homClass_zero]
  refine congrArg _ ((Iso.eq_inv_comp _).2 ?_)
  refine (DerivedCategory.Q.map_comp _ _).symm.trans ?_
  rw [resolutionι_naturality]
  exact DerivedCategory.Q.map_comp _ _

end Derived


end LocalFamily

end FaceDiagram
