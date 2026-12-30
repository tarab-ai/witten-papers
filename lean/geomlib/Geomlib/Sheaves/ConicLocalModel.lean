/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCohomology
import Geomlib.Sheaves.LocalFamilyMinimal
import Geomlib.Sheaves.LocalFamilyStalk
import Geomlib.Sheaves.LocalFamilyTotal

/-!
# Complexes of conic sheaves and families with a local differential

Let `X` be covered by cones that are indexed by the faces of a finite simplicial complex `K`, for
example by the nerve of a finite family of sets, see `ConicCover`. Let `F` be a complex of sheaves
of `k`-modules on `X` that is conic for the covering. A *local model* of `F` is a family `Y` of
graded modules `Y J`, for the faces `J` of `K`, with a local differential, see
`Geomlib.Sheaves.LocalFamily`, that represents the model of `F` in the derived category of the
diagrams. In terms of `Y` we describe

* the shifted morphisms `F ⟶ F'⟦n⟧`: they are the closed local maps `Y → Y'` of degree `n`, up to
  the boundaries;
* the cohomology of `F`: it is the cohomology of the product of the modules `Y J`, with the
  differential of `Y`;
* the stalk of `F` at the vertex `p_J`: it is the complex `Y J`, with the diagonal part of the
  differential.

The descriptions are compatible with the composition, and with the action of the shifted morphisms
on the cohomology and on the stalks. A closed local map acts on the cohomology by its application to
the elements, and on the stalk at `p_J` through its diagonal part `Y J → Y' J`.

Over a field every `F` has a local model with a strictly local differential. Then `Y J` is the
cohomology of the stalk at `p_J`.

The results about the morphisms and about the cohomology need modules that are injective, on the
side of the target; over a field this is always true.

## Main definitions

* `ConicCover.totalHomologyEquiv`: the cohomology of a conic complex is the cohomology of the total
  complex of a complex of diagrams.
* `ConicCover.LocalModel C F`: the local models of `F`.
* `ConicCover.LocalModel.ofCochainComplex`, `ConicCover.LocalModel.ofSheafModel`,
  `ConicCover.LocalModel.const`: a complex of diagrams, a single diagram, and the constant diagram
  as local models.
* `ConicCover.LocalModel.homMap`: the class of a closed local map, a shifted morphism.
* `ConicCover.LocalModel.endEquiv`: the algebra of the shifted endomorphisms of `F`.
* `ConicCover.LocalModel.cohomologyMap`: the class of a closed element, a cohomology class of `F`.
* `ConicCover.LocalModel.stalkIso`, `ConicCover.LocalModel.stalkEquiv`: the stalks at the vertices
  and their cohomology.

## Main results

* `ConicCover.exists_localModel`: the existence over a field.
* `ConicCover.LocalModel.homMap_surjective`, `ConicCover.LocalModel.homMap_eq_zero_iff`,
  `ConicCover.LocalModel.homMap_comp`: the shifted morphisms.
* `ConicCover.LocalModel.cohomologyMap_surjective`,
  `ConicCover.LocalModel.cohomologyMap_eq_zero_iff`, `ConicCover.LocalModel.cohomologyMap_apply`:
  the cohomology, with the action of the shifted morphisms.
* `ConicCover.LocalModel.homMap_stalk`, `ConicCover.LocalModel.shiftMap_stalkEquiv`: the action on
  the stalks. There is no sign with respect to `ConicCover.LocalModel.stalkEquiv`; see
  `ConicCover.LocalModel.ofCochainComplex` for the sign in this isomorphism.
-/

open CategoryTheory Abelian DerivedCategory TopologicalSpace

universe w₁ w₂ w₃ w₄ u

namespace ConicCover

/-- The composition of shifted morphisms and isomorphisms of the objects. -/
private theorem conj_comp {A : Type*} [Category* A] [HasShift A ℤ] {X X' Y Y' Z Z' : A}
    (u : X ≅ X') (v : Y ≅ Y') (w : Z ≅ Z') {a b c : ℤ} (f : ShiftedHom X Y a)
    (g : ShiftedHom Y Z b) (h : b + a = c) :
    ShiftedHom.comp (u.inv ≫ f ≫ v.hom⟦a⟧' : ShiftedHom X' Y' a)
      (v.inv ≫ g ≫ w.hom⟦b⟧' : ShiftedHom Y' Z' b) h = u.inv ≫ f.comp g h ≫ w.hom⟦c⟧' := by
  have h1 := (CategoryTheory.shiftFunctorAdd' A b a c h).inv.naturality w.hom
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc _ v.hom, v.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact congrArg (fun t => u.inv ≫ f ≫ g⟦a⟧' ≫ t) h1

/-- The image of a shifted morphism that is composed with isomorphisms of the objects. -/
private theorem conj_map {A B : Type*} [Category* A] [HasShift A ℤ] [Category* B] [HasShift B ℤ]
    (G : A ⥤ B) [G.CommShift ℤ] {X X' Y Y' : A} (u : X ≅ X') (v : Y ≅ Y') {a : ℤ}
    (f : ShiftedHom X Y a) : ShiftedHom.map (u.inv ≫ f ≫ v.hom⟦a⟧' : ShiftedHom X' Y' a) G =
      G.map u.inv ≫ f.map G ≫ (G.map v.hom)⟦a⟧' := by
  simp [ShiftedHom.map]

/-- A linear map that factors through a surjective linear map. -/
private noncomputable def factor {R A B D : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D] {f : A →ₗ[R] B}
    (hf : Function.Surjective f) (g : A →ₗ[R] D) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    B →ₗ[R] D :=
  (LinearMap.ker f).liftQ g h ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap

private theorem factor_apply {R A B D : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D] {f : A →ₗ[R] B}
    (hf : Function.Surjective f) (g : A →ₗ[R] D) (h : LinearMap.ker f ≤ LinearMap.ker g) (x : A) :
    factor hf g h (f x) = g x := by
  have h1 : (f.quotKerEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  exact congrArg ((LinearMap.ker f).liftQ g h) h1

open ModuleSheaf FaceDiagram FaceDiagram.LocalFamily

variable {ι : Type u} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} [Finite K.faces]
  {X : TopCat.{u}} {C : ConicCover K.faces X}

section Ring

variable {k : Type u} [CommRing k] [HasDerivedCategory.{w₁} (ModuleSheaf k X)]
  [HasDerivedCategory.{w₂} (K.faces ⥤ ModuleSheaf k X)] [HasDerivedCategory.{w₃} (ModuleCat.{u} k)]
  [HasDerivedCategory.{w₄} (K.faces ⥤ ModuleCat.{u} k)]
  {F F' F'' : DerivedCategory (ModuleSheaf k X)}

/-- **The cohomology of a conic complex** `F` is the cohomology of the total complex of a complex of
diagrams `L` that represents a model of `F`. Here `L` is bounded below and consists of injective
modules, for example of vector spaces over a field. -/
noncomputable def totalHomologyEquiv (hF : C.isConicComplex k F) (M : C.Model F)
    (L : CochainComplex (K.faces ⥤ ModuleCat.{u} k) ℤ) (e : M.diagram ≅ Q.obj L) (a : ℤ)
    [L.IsStrictlyGE a] [∀ (q : ℤ) (J : K.faces), Injective ((L.X q).obj J)] (n : ℤ) :
    (totalFunctor.obj L.asFunctor).homology n ≃ₗ[k]
      ShiftedHom ((singleFunctor (ModuleSheaf k X) 0).obj ((const k X).obj (.of k k))) F n :=
  LocalFamily.totalHomologyEquiv L a n ≪≫ₗ
    Linear.homCongr k (.refl _) ((shiftFunctor _ n).mapIso e.symm) ≪≫ₗ
      (homEquiv (isConicComplex_singleFunctor (fun I => (C.cone I).isConic_const _) 0) hF
        ((SheafModel.ofConst _).toModel 0) M n).symm

variable (C F) in
/-- **A local model** of a complex of sheaves `F` that is conic for the covering `C`: a family of
graded modules on the faces of `K`, with a local differential, whose object of the derived category
is a model of `F`. The family is homotopy equivalent to a bounded complex of diagrams. -/
structure LocalModel where
  /-- The family of graded modules with a local differential. -/
  family : LocalFamily K.faces k
  /-- The model of `F`. -/
  model : C.Model F
  /-- The object of the family is the diagram of the model. -/
  iso : family.derivedObject ≅ model.diagram
  isConicComplex : C.isConicComplex k F
  exists_complex : ∃ (M : CochainComplex (K.faces ⥤ ModuleCat.{u} k) ℤ) (a b : ℤ),
    M.IsStrictlyGE a ∧ M.IsStrictlyLE b ∧ HomotopyEquivalent family (ofComplex M)

namespace LocalModel

/-- The family is homotopy equivalent to a complex of diagrams of injective modules that is bounded
below. Over a field every local model has this property. -/
class IsInjective (m : C.LocalModel F) : Prop where
  exists_injective : ∃ (M : CochainComplex (K.faces ⥤ ModuleCat.{u} k) ℤ) (a : ℤ),
    M.IsStrictlyGE a ∧ (∀ (q : ℤ) (J : K.faces), Injective ((M.X q).obj J)) ∧
      HomotopyEquivalent m.family (ofComplex M)

instance [IsSemisimpleRing k] (m : C.LocalModel F) : m.IsInjective :=
  let ⟨M, a, _, h, _, h'⟩ := m.exists_complex
  ⟨M, a, h, fun _ _ => injective_of_isSemisimpleRing _, h'⟩

/-- A bounded complex `L` of diagrams that represents a model of `F` is a local model of `F`.

The differential of the family `ofComplex L` is `(-1) ^ dim J • d` on the diagonal. So the
isomorphism of its value at `J` with the complex `L J` is multiplication by `(-1) ^ (p * dim J)` in
the degree `p`. If one identifies the modules without this sign, then a closed local map of degree
`n` acts on the stalk at `p_J` by `(-1) ^ (n * dim J)` times its diagonal part. -/
noncomputable def ofCochainComplex (hF : C.isConicComplex k F) (M : C.Model F)
    (L : CochainComplex (K.faces ⥤ ModuleCat.{u} k) ℤ) (e : M.diagram ≅ Q.obj L) (a b : ℤ)
    [L.IsStrictlyGE a] [L.IsStrictlyLE b] : C.LocalModel F where
  family := ofComplex L
  model := M
  iso := (derivedObjectIso L).symm ≪≫ e.symm
  isConicComplex := hF
  exists_complex := ⟨L, a, b, ‹_›, ‹_›, .refl _⟩

/-- A diagram that is a model of a conic sheaf `G` is a local model of `G`, in degree zero. -/
noncomputable def ofSheafModel {G : ModuleSheaf k X} (hG : C.isConic k G) (M : C.SheafModel G) :
    C.LocalModel ((singleFunctor (ModuleSheaf k X) 0).obj G) where
  family := ofDiagram M.diagram
  model := M.toModel 0
  iso := (derivedObjectDiagramIso M.diagram).symm
  isConicComplex := isConicComplex_singleFunctor hG 0
  exists_complex := ⟨_, 0, 0, inferInstance, inferInstance, homotopyEquivalent_ofDiagram _⟩

variable (C k) in
/-- **The local model of the constant sheaf** `k` is the constant diagram `k`. -/
noncomputable def const : C.LocalModel
    ((singleFunctor (ModuleSheaf k X) 0).obj ((ModuleSheaf.const k X).obj (.of k k))) :=
  ofSheafModel (fun I => (C.cone I).isConic_const _) (.ofConst _)

/-! ### The morphisms -/

section Hom

variable (m : C.LocalModel F) (m' : C.LocalModel F') (m'' : C.LocalModel F'') (n : ℤ)

/-- The shifted morphisms between the objects of the families are those between `F` and `F'`. -/
private noncomputable def objectEquiv :
    ShiftedHom m.family.derivedObject m'.family.derivedObject n ≃ₗ[k] ShiftedHom F F' n :=
  Linear.homCongr k m.iso ((shiftFunctor _ n).mapIso m'.iso) ≪≫ₗ
    (homEquiv m.isConicComplex m'.isConicComplex m.model m'.model n).symm

/-- **The class of a closed local map** between local models of `F` and `F'`, as a shifted morphism
from `F` to `F'`. -/
noncomputable def homMap : closedHom m.family m'.family n →ₗ[k] ShiftedHom F F' n :=
  (objectEquiv m m' n).toLinearMap ∘ₗ homClass m.family m'.family n

/-- The class of a closed local map as a morphism between the models. -/
theorem homEquiv_homMap (f : closedHom m.family m'.family n) :
    homEquiv m.isConicComplex m'.isConicComplex m.model m'.model n (homMap m m' n f) =
      m.iso.inv ≫ homClass m.family m'.family n f ≫ m'.iso.hom⟦n⟧' :=
  ((homEquiv m.isConicComplex m'.isConicComplex m.model m'.model n).apply_symm_apply _).trans
    ((Linear.homCongr_apply k _ _ _).trans (Category.assoc _ _ _))

/-- **Every shifted morphism is the class of a closed local map.** -/
theorem homMap_surjective [m'.IsInjective] : Function.Surjective (homMap m m' n) := by
  obtain ⟨M, a, b, _, _, h⟩ := m.exists_complex
  obtain ⟨M', a', _, _, h'⟩ := IsInjective.exists_injective (m := m')
  exact (objectEquiv m m' n).surjective.comp (homClass_surjective a b a' h h' n)

variable {m m' n} in
/-- **The closed local maps with the class zero are the boundaries.** -/
theorem homMap_eq_zero_iff [m'.IsInjective] {f : closedHom m.family m'.family n} :
    homMap m m' n f = 0 ↔ f.1 ∈ boundaryHom m.family m'.family n := by
  obtain ⟨M, a, b, _, _, h⟩ := m.exists_complex
  obtain ⟨M', a', _, _, h'⟩ := IsInjective.exists_injective (m := m')
  exact (map_eq_zero_iff _ (objectEquiv m m' n).injective).trans
    (homClass_eq_zero_iff a b a' h h' f)

theorem homMap_id : homMap m m 0 ⟨LinearMap.id, id_mem_closedHom⟩ = .mk₀ 0 rfl (𝟙 F) := by
  refine (homEquiv m.isConicComplex m.isConicComplex m.model m.model 0).injective ?_
  rw [homEquiv_homMap, homEquiv_id, homClass_id]
  refine (congrArg (m.iso.inv ≫ ·) ((ShiftedHom.comp_mk₀ _ 0 rfl _).symm.trans
    (ShiftedHom.mk₀_id_comp 0 rfl _))).trans ((ShiftedHom.mk₀_comp 0 rfl _ _).symm.trans ?_)
  rw [ShiftedHom.mk₀_comp_mk₀, m.iso.inv_hom_id]

/-- **The class is multiplicative.** On the left is the composition `g ∘ f` of linear maps, on the
right the composition "first `f`, then `g`" of shifted morphisms. -/
theorem homMap_comp {a b c : ℤ} (h : b + a = c) (g : closedHom m'.family m''.family b)
    (f : closedHom m.family m'.family a) :
    homMap m m'' c ⟨g.1 ∘ₗ f.1, comp_mem_closedHom ((add_comm a b).trans h) g.2 f.2⟩ =
      (homMap m m' a f).comp (homMap m' m'' b g) h := by
  refine (homEquiv m.isConicComplex m''.isConicComplex m.model m''.model c).injective ?_
  rw [homEquiv_homMap, homEquiv_comp _ m'.isConicComplex _ _ m'.model, homEquiv_homMap,
    homEquiv_homMap, homClass_comp h]
  exact (conj_comp _ _ _ _ _ h).symm

private theorem of_homMap_mul {a b : ℤ} (g : closedEnd m.family b) (f : closedEnd m.family a) :
    ShiftedEnd.of (homMap m m (b + a) ⟨g.1 * f.1, SetLike.mul_mem_graded g.2 f.2⟩) =
      ShiftedEnd.of (homMap m m b g) * ShiftedEnd.of (homMap m m a f) :=
  (congrArg ShiftedEnd.of (homMap_comp m m m rfl g f)).trans (ShiftedEnd.of_mul_of _ _ rfl).symm

/-- The class of the closed local endomorphisms, as a homomorphism of graded algebras. -/
private noncomputable def endMap : (DirectSum ℤ fun n => closedEnd m.family n) →ₐ[k] ShiftedEnd F :=
  DirectSum.toAlgebra k (closedEnd m.family ·)
    (fun n => DirectSum.lof k ℤ (fun n => ShiftedHom F F n) n ∘ₗ homMap m m n)
    (congrArg ShiftedEnd.of (homMap_id m)) (of_homMap_mul m)

private theorem endMap_of (f : closedEnd m.family n) :
    endMap m (DirectSum.of (closedEnd m.family ·) n f) = .of (homMap m m n f) :=
  DirectSum.toSemiring_of (fun n => (DirectSum.lof k ℤ (fun n => ShiftedHom F F n) n ∘ₗ
    homMap m m n).toAddMonoidHom) (congrArg ShiftedEnd.of (homMap_id m)) (of_homMap_mul m) n f

private theorem endMap_apply (x : DirectSum ℤ fun n => closedEnd m.family n) :
    (endMap m x : DirectSum ℤ fun n => ShiftedHom F F n) n = homMap m m n (x n) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i f =>
    rw [endMap_of]
    by_cases h : i = n
    · subst h
      rw [DirectSum.of_eq_same]
      exact DirectSum.of_eq_same _ _
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy]
    exact (map_add _ _ _).symm

private theorem endMap_eq_zero_iff [m.IsInjective] {x : DirectSum ℤ fun n => closedEnd m.family n} :
    endMap m x = 0 ↔ x ∈ boundaryIdeal m.family := by
  refine ⟨fun h n => homMap_eq_zero_iff.1 ?_, fun h => DFinsupp.ext fun n => ?_⟩
  · rw [← endMap_apply, h]
    rfl
  · exact (endMap_apply m n x).trans (homMap_eq_zero_iff.2 (h n))

private theorem endMap_surjective [m.IsInjective] : Function.Surjective (endMap m) := fun x => by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n x =>
    obtain ⟨f, hf⟩ := homMap_surjective m m n x
    exact ⟨DirectSum.of _ n f, (endMap_of m n f).trans (congrArg ShiftedEnd.of hf)⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

/-- **The algebra of the shifted endomorphisms** of `F` is the cohomology algebra of the local
endomorphisms of the family of a local model. -/
noncomputable def endEquiv [m.IsInjective] : EndCohomology m.family ≃ₐ[k] ShiftedEnd F :=
  .ofBijective (Ideal.Quotient.liftₐ (boundaryIdeal m.family) (endMap m)
    fun _ => (endMap_eq_zero_iff m).2)
      ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem.2 ((endMap_eq_zero_iff m).1 hx), fun y =>
          let ⟨x, hx⟩ := endMap_surjective m y
          ⟨Ideal.Quotient.mk _ x, hx⟩⟩

/-- The isomorphism `endEquiv` is given by the classes of the closed local endomorphisms. -/
theorem endEquiv_mk_of [m.IsInjective] (f : closedHom m.family m.family n) :
    endEquiv m (Ideal.Quotient.mk _ (DirectSum.of (closedEnd m.family ·) n f)) =
      .of (homMap m m n f) :=
  endMap_of m n f

end Hom

/-! ### The cohomology -/

section Cohomology

variable (m : C.LocalModel F) (m' : C.LocalModel F') (n : ℤ)

/-- The value of a closed local map from the constant diagram at the cochain `1`. -/
private noncomputable def oneMap (Y : LocalFamily K.faces k) :
    closedHom (ofDiagram (constDiagram k K)) Y n →ₗ[k]
      ↥(Y.totalGrading n ⊓ LinearMap.ker Y.D) where
  toFun f := ⟨f.1 (oneCochain k K), one_mem_of_mem_closedHom f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [HasDerivedCategory.{w₃} (ModuleCat.{u} k)]
  [HasDerivedCategory.{w₄} (K.faces ⥤ ModuleCat.{u} k)] in
private theorem oneMap_surjective (Y : LocalFamily K.faces k) :
    Function.Surjective (oneMap n Y) := fun x =>
  let ⟨f, hf, h⟩ := exists_closedHom_one_eq x.2.1 x.2.2
  ⟨⟨f, hf⟩, Subtype.ext h⟩

omit [HasDerivedCategory.{w₃} (ModuleCat.{u} k)]
  [HasDerivedCategory.{w₄} (K.faces ⥤ ModuleCat.{u} k)] in
private theorem mem_boundaryHom_iff_oneMap {Y : LocalFamily K.faces k}
    (f : closedHom (ofDiagram (constDiagram k K)) Y n) :
    f.1 ∈ boundaryHom _ Y n ↔ ∃ y ∈ Y.totalGrading (n - 1), Y.D y = (oneMap n Y f).1 :=
  mem_boundaryHom_iff_one f.2

/-- **The class of a closed element** of degree `n` of the product of the modules, as a cohomology
class of `F` of degree `n`. It is the class of a closed local map from the constant diagram with the
value `x` at the cochain `1`, see `ConicCover.LocalModel.cohomologyMap_one`. -/
noncomputable def cohomologyMap : ↥(m.family.totalGrading n ⊓ LinearMap.ker m.family.D) →ₗ[k]
    ShiftedHom ((singleFunctor (ModuleSheaf k X) 0).obj ((ModuleSheaf.const k X).obj (.of k k)))
      F n :=
  factor (oneMap_surjective n m.family) (homMap (.const C k) m n) fun f hf => by
    have h1 : f.1 ∈ boundaryHom _ m.family n := (mem_boundaryHom_iff_oneMap n f).2
      ⟨0, Submodule.zero_mem _, (map_zero _).trans (congrArg Subtype.val hf).symm⟩
    exact (congrArg (objectEquiv _ _ n) (homClass_eq_zero h1)).trans (map_zero _)

theorem cohomologyMap_one (f : closedHom (ofDiagram (constDiagram k K)) m.family n) :
    cohomologyMap m n ⟨f.1 (oneCochain k K), one_mem_of_mem_closedHom f.2⟩ =
      homMap (.const C k) m n f :=
  factor_apply (oneMap_surjective n m.family) _ _ f

/-- **Every cohomology class is the class of a closed element.** -/
theorem cohomologyMap_surjective [m.IsInjective] : Function.Surjective (cohomologyMap m n) :=
  fun α =>
    let ⟨f, hf⟩ := homMap_surjective (.const C k) m n α
    ⟨_, (cohomologyMap_one m n f).trans hf⟩

variable {m n} in
/-- **The closed elements with the class zero are the boundaries.** -/
theorem cohomologyMap_eq_zero_iff [m.IsInjective]
    {x : ↥(m.family.totalGrading n ⊓ LinearMap.ker m.family.D)} :
    cohomologyMap m n x = 0 ↔ ∃ y ∈ m.family.totalGrading (n - 1), m.family.D y = x.1 := by
  obtain ⟨f, rfl⟩ := oneMap_surjective n m.family x
  refine Iff.trans ?_ (mem_boundaryHom_iff_oneMap n f)
  exact (Eq.congr_left (cohomologyMap_one m n f)).trans homMap_eq_zero_iff

/-- **The action of the shifted morphisms on the cohomology** is the application of the local maps
to the elements. -/
theorem cohomologyMap_apply {a b c : ℤ} (h : b + a = c) (g : closedHom m.family m'.family b)
    (x : ↥(m.family.totalGrading a ⊓ LinearMap.ker m.family.D))
    (hx : g.1 x.1 ∈ m'.family.totalGrading c ⊓ LinearMap.ker m'.family.D) :
    cohomologyMap m' c ⟨g.1 x.1, hx⟩ = (cohomologyMap m a x).comp (homMap m m' b g) h := by
  obtain ⟨f, rfl⟩ := oneMap_surjective a m.family x
  refine (cohomologyMap_one m' c ⟨g.1 ∘ₗ f.1, comp_mem_closedHom ((add_comm a b).trans h) g.2
    f.2⟩).trans ((homMap_comp (.const C k) m m' h g f).trans ?_)
  exact congrArg (fun t => ShiftedHom.comp t (homMap m m' b g) h) (cohomologyMap_one m a f).symm

/-- For a complex of diagrams of injective modules the classes of the closed elements are given by
the isomorphism with the cohomology of the total complex. -/
theorem totalHomologyEquiv_totalClass (hF : C.isConicComplex k F) (M : C.Model F)
    (L : CochainComplex (K.faces ⥤ ModuleCat.{u} k) ℤ) (e : M.diagram ≅ Q.obj L) (a b : ℤ)
    [L.IsStrictlyGE a] [L.IsStrictlyLE b] [∀ (q : ℤ) (J : K.faces), Injective ((L.X q).obj J)]
    (x : ↥((ofComplex L).totalGrading n ⊓ LinearMap.ker (ofComplex L).D)) :
    totalHomologyEquiv hF M L e a n (totalClass L n x) =
      cohomologyMap (ofCochainComplex hF M L e a b) n x := by
  obtain ⟨f, rfl⟩ := oneMap_surjective n (ofComplex L) x
  refine Eq.trans ?_ (cohomologyMap_one (ofCochainComplex hF M L e a b) n f).symm
  refine (homEquiv (const C k).isConicComplex hF (const C k).model M n).injective ?_
  refine Eq.trans ?_ (homEquiv_homMap (.const C k) (ofCochainComplex hF M L e a b) n f).symm
  refine ((homEquiv (const C k).isConicComplex hF (const C k).model M n).apply_symm_apply
    _).trans ?_
  refine (congrArg (Linear.homCongr k (.refl _) ((shiftFunctor _ n).mapIso e.symm))
    ((LocalFamily.totalHomologyEquiv_class L a n f).trans (constHomClass_apply L n f))).trans ?_
  rw [Linear.homCongr_apply]
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ((Category.assoc _ _ _).trans ?_)
  refine congrArg ((derivedObjectDiagramIso (constDiagram k K)).hom ≫ ·) ?_
  exact (Category.assoc _ _ _).trans (congrArg (homClass _ (ofComplex L) n f ≫ ·)
    ((shiftFunctor _ n).map_comp (derivedObjectIso L).inv e.inv).symm)

end Cohomology

/-! ### The stalks -/

section Stalks

variable (m : C.LocalModel F) (m' : C.LocalModel F') {n : ℤ}

/-- The value of the object of the family at `J` is the stalk at the vertex. -/
private noncomputable def valueIso (J : K.faces) :
    (derivedEvaluation (ModuleCat.{u} k) J).obj m.family.derivedObject ≅
      (stalk k (C.cone J).vertex).mapDerivedCategory.obj F :=
  (derivedEvaluation (ModuleCat.{u} k) J).mapIso m.iso ≪≫ m.model.stalkIso J

private theorem homClass_valueIso (f : closedHom m.family m'.family n) (J : K.faces) :
    (homClass m.family m'.family n f).map (derivedEvaluation (ModuleCat.{u} k) J) ≫
        (valueIso m' J).hom⟦n⟧' = (valueIso m J).hom ≫
      (homMap m m' n f).map (stalk k (C.cone J).vertex).mapDerivedCategory := by
  have h1 := homEquiv_stalk m.isConicComplex m'.isConicComplex m.model m'.model
    (homMap m m' n f) J
  rw [homEquiv_homMap, conj_map, Category.assoc, Category.assoc, ← Functor.map_comp] at h1
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact ((Iso.inv_comp_eq ((derivedEvaluation (ModuleCat.{u} k) J).mapIso m.iso)).1 h1)

/-- **The stalk of** `F` **at the vertex** `p_J` is the complex `Y J`, with the diagonal part
`Y J → Y J` of the differential, where `Y` is the family of the local model. -/
noncomputable def stalkIso (J : K.faces) :
    (stalk k (C.cone J).vertex).mapDerivedCategory.obj F ≅ Q.obj (m.family.valueComplex J) :=
  (valueIso m J).symm ≪≫ m.family.derivedValueIso J

/-- **The class of a closed local map acts on the stalks** at the vertices through its diagonal
part. -/
theorem homMap_stalk (f : closedHom m.family m'.family n) (J : K.faces) :
    (homMap m m' n f).map (stalk k (C.cone J).vertex).mapDerivedCategory ≫
        (m'.stalkIso J).hom⟦n⟧' =
      (m.stalkIso J).hom ≫ (valueCocycle f J).derivedClass := by
  have h1 := (Iso.inv_comp_eq (valueIso m J)).2 (homClass_valueIso m m' f J)
  refine (congrArg (· ≫ _) h1.symm).trans ?_
  refine Eq.trans ?_ ((congrArg ((valueIso m J).inv ≫ ·)
    (homClass_map_derivedEvaluation f J)).trans (Category.assoc _ _ _).symm)
  simp only [stalkIso, Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc _ (valueIso m' J).hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The cohomology of the stalk at the vertex** `p_J`, for a strictly local differential: it is
the graded module `Y J`, where `Y` is the family of the local model. -/
noncomputable def stalkEquiv (hm : LinearMap.IsStrictlyLocal m.family.D) (J : K.faces) (q : ℤ) :
    m.family.grading J q ≃ₗ[k] (homologyFunctor (ModuleCat.{u} k) q).obj
      ((stalk k (C.cone J).vertex).mapDerivedCategory.obj F) :=
  valueCohomologyEquiv hm J q ≪≫ₗ
    ((homologyFunctor (ModuleCat.{u} k) q).mapIso (valueIso m J)).toLinearEquiv

/-- **The action on the cohomology of the stalks** is the diagonal part of the local map. No sign
occurs with respect to `stalkEquiv`. -/
theorem shiftMap_stalkEquiv (hm : LinearMap.IsStrictlyLocal m.family.D)
    (hm' : LinearMap.IsStrictlyLocal m'.family.D) (f : closedHom m.family m'.family n)
    (J : K.faces) {q q' : ℤ} (h : n + q = q') (x : m.family.grading J q) :
    (homologyFunctor (ModuleCat.{u} k) 0).shiftMap
      ((homMap m m' n f).map (stalk k (C.cone J).vertex).mapDerivedCategory) q q' h
        (m.stalkEquiv hm J q x) = m'.stalkEquiv hm' J q' ⟨LinearMap.diagMap f.1 J x.1,
          ((add_comm q n).trans h) ▸ hasDegree_diagMap f.2.1 J q x.1 x.2⟩ := by
  have h1 := congrArg (fun a => (homologyFunctor (ModuleCat.{u} k) 0).shiftMap a q q' h)
    (homClass_valueIso m m' f J)
  rw [Functor.shiftMap_comp, Functor.shiftMap_comp'] at h1
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1)
    (valueCohomologyEquiv hm J q x)).symm.trans ?_
  exact congrArg ((homologyFunctor (ModuleCat.{u} k) q').map (valueIso m' J).hom)
    (shiftMap_valueCohomologyEquiv hm hm' f J h x)

end Stalks

end LocalModel

end Ring

/-! ### Existence over a field -/

/-- **Every conic complex of sheaves of vector spaces has a local model** with a strictly local
differential, whose modules are the direct sums of their parts of degree `n`. By
`ConicCover.LocalModel.stalkEquiv` its modules are the cohomologies of the stalks at the vertices.
-/
theorem exists_localModel {k : Type u} [Field k] [HasDerivedCategory.{w₁} (ModuleSheaf k X)]
    [HasDerivedCategory.{w₂} (K.faces ⥤ ModuleSheaf k X)]
    [HasDerivedCategory.{w₃} (ModuleCat.{u} k)]
    [HasDerivedCategory.{w₄} (K.faces ⥤ ModuleCat.{u} k)]
    {F : DerivedCategory (ModuleSheaf k X)} (hF : C.isConicComplex k F) :
    ∃ m : C.LocalModel F, LinearMap.IsStrictlyLocal m.family.D ∧
      ∀ J, DirectSum.IsInternal (m.family.grading J) := by
  obtain ⟨M⟩ := nonempty_model hF
  obtain ⟨L, a, b, _, _, ⟨e⟩⟩ := M.exists_cochainComplex hF.1
  obtain ⟨Y, h1, h2, h3, -⟩ := exists_minimalModel L a b
  obtain ⟨i⟩ := h2.nonempty_iso
  exact ⟨⟨Y, M, i ≪≫ (derivedObjectIso L).symm ≪≫ e.symm, hF, ⟨L, a, b, ‹_›, ‹_›, h2⟩⟩, h1, h3⟩

end ConicCover
