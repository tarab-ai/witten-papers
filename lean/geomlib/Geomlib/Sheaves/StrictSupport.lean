/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Order.Hom.Lattice

/-!
# Decomposition by strict support

Let `A` be an abelian category and let `S` be a partially ordered set with infima, whose elements
are thought of as closed subsets of a space. A *family of supports* gives for every `a : S` a Serre
class of `A`, the objects supported in `a`, such that an object is supported in `a ⊓ b` if and only
if it is supported in `a` and in `b`. An object `X` has the *strict support* `a` if it is supported
in `a` and has no nonzero subobject and no nonzero quotient with a smaller support.

There are no nonzero morphisms between objects with different strict supports. So a decomposition of
an object into summands with different strict supports is unique, and every morphism between such
objects is diagonal.

## Main definitions

* `SupportFamily A S`: a family of supports. Examples are given by `SupportFamily.ofExact` (the
  objects killed by exact functors) and `SupportFamily.comap`.
* `SupportFamily.HasStrictSupport X a`: the object `X` has the strict support `a`.
* `SupportFamily.Decomposition P`: a decomposition of `P` by strict support.
* `SupportFamily.Decomposition.le D b`: the sum of the summands with support contained in `b`.

## Main results

* `SupportFamily.HasStrictSupport.hom_eq_zero`: morphisms between objects with different strict
  supports are zero.
* `SupportFamily.HasStrictSupport.eq_zero_of_supp_image`: an endomorphism whose image has a smaller
  support is zero.
* `SupportFamily.Decomposition.ι_comp_comp_π_eq_zero`, `SupportFamily.Decomposition.mk_ι_eq`,
  `SupportFamily.Decomposition.endEquiv`: morphisms are diagonal; the summands are unique as
  subobjects; the endomorphism ring is the product of the endomorphism rings of the summands.
* `SupportFamily.Decomposition.isColocal_ιLE`, `SupportFamily.Decomposition.isLocal_πLE`,
  `SupportFamily.Decomposition.isIso_comp`: the summands with support in `b` form the largest
  subobject and the largest quotient of `P` with support in `b`. If `u : B ⟶ P` and `v : P ⟶ B'` are
  universal for the objects with support in `b`, then `u ≫ v` is an isomorphism, and the image of
  `u` is this subobject.
* `SupportFamily.Decomposition.ofBiproduct`, `SupportFamily.Decomposition.map`: construction of
  decompositions, and their behaviour under additive functors.
-/

open CategoryTheory Limits

universe v u

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A : Type u} [Category.{v} A] [Abelian A] {S : Type*} [SemilatticeInf S]

/-! ### Families of supports -/

/-- **A family of supports**: a Serre class `supp a` for every `a : S`, such that the objects of
`supp (a ⊓ b)` are the common objects of `supp a` and `supp b`. -/
structure SupportFamily (A : Type u) [Category.{v} A] [Abelian A] (S : Type*)
    [SemilatticeInf S] where
  /-- The objects supported in `a`. -/
  supp : S → ObjectProperty A
  isSerreClass (a : S) : (supp a).IsSerreClass
  supp_inf (a b : S) : supp (a ⊓ b) = supp a ⊓ supp b

namespace SupportFamily

section Basic

variable (𝒮 : SupportFamily A S)

instance (a : S) : (𝒮.supp a).IsSerreClass :=
  𝒮.isSerreClass a

theorem supp_inf_iff {a b : S} {X : A} : 𝒮.supp (a ⊓ b) X ↔ 𝒮.supp a X ∧ 𝒮.supp b X := by
  rw [𝒮.supp_inf]
  rfl

/-- An object supported in `a` is supported in every `b ≥ a`. -/
theorem supp_mono : Monotone 𝒮.supp := fun a b h X hX => by
  rw [← inf_eq_left.2 h, supp_inf_iff] at hX
  exact hX.2

/-- The family of supports along a map of the index sets that preserves infima. -/
def comap {S' : Type*} [SemilatticeInf S'] (φ : InfHom S' S) : SupportFamily A S' where
  supp a := 𝒮.supp (φ a)
  isSerreClass _ := inferInstance
  supp_inf a b := by rw [map_inf, 𝒮.supp_inf]

@[simp]
theorem comap_supp {S' : Type*} [SemilatticeInf S'] (φ : InfHom S' S) (a : S') :
    (𝒮.comap φ).supp a = 𝒮.supp (φ a) :=
  rfl

/-- The family of supports given by exact functors `F a`: an object is supported in `a` if `F a`
maps it to zero. The functor `F a` is thought of as the restriction to the complement of `a`; the
condition says that an object is zero on the complement of `a ⊓ b` if and only if it is zero on the
complements of `a` and of `b`. -/
def ofExact {B : S → Type*} [∀ a, Category* (B a)] [∀ a, Abelian (B a)] (F : ∀ a, A ⥤ B a)
    [∀ a, PreservesFiniteLimits (F a)] [∀ a, PreservesFiniteColimits (F a)]
    (h : ∀ a b X, IsZero ((F (a ⊓ b)).obj X) ↔ IsZero ((F a).obj X) ∧ IsZero ((F b).obj X)) :
    SupportFamily A S where
  supp a := ObjectProperty.inverseImage IsZero (F a)
  isSerreClass _ := inferInstance
  supp_inf a b := by
    ext X
    exact h a b X

theorem ofExact_supp {B : S → Type*} [∀ a, Category* (B a)] [∀ a, Abelian (B a)]
    (F : ∀ a, A ⥤ B a) [∀ a, PreservesFiniteLimits (F a)] [∀ a, PreservesFiniteColimits (F a)]
    (h : ∀ a b X, IsZero ((F (a ⊓ b)).obj X) ↔ IsZero ((F a).obj X) ∧ IsZero ((F b).obj X))
    (a : S) (X : A) : (ofExact F h).supp a X ↔ IsZero ((F a).obj X) :=
  Iff.rfl

/-- Finite sums of objects supported in `a` are supported in `a`. -/
theorem supp_biproduct {a : S} {J : Type*} [Finite J] {X : J → A} (h : ∀ j, 𝒮.supp a (X j)) :
    𝒮.supp a (⨁ X) := by
  have h1 : (𝒮.supp a).IsClosedUnderBinaryProducts := by
    refine ⟨fun Z ⟨p⟩ => ?_⟩
    let e : Z ≅ p.diag.obj ⟨.left⟩ ⊞ p.diag.obj ⟨.right⟩ :=
      p.isLimit.conePointsIsoOfNatIso (BinaryBiproduct.isLimit _ _) (diagramIsoPair p.diag)
    exact (𝒮.supp a).prop_of_iso e.symm
      ((𝒮.supp a).prop_biprod (p.prop_diag_obj _) (p.prop_diag_obj _))
  have := ObjectProperty.IsClosedUnderFiniteProducts.mk' (P := 𝒮.supp a)
  exact (𝒮.supp a).prop_of_iso (biproduct.isoProduct X).symm ((𝒮.supp a).prop_product h)

end Basic

/-! ### Strict support -/

variable (𝒮 : SupportFamily A S)

/-- The object `X` has the **strict support** `a`: it is supported in `a`, and it has no nonzero
subobject and no nonzero quotient with a smaller support. -/
structure HasStrictSupport (X : A) (a : S) : Prop where
  supp : 𝒮.supp a X
  isZero_of_mono : ∀ b < a, ∀ (Y : A) (i : Y ⟶ X) [Mono i], 𝒮.supp b Y → IsZero Y
  isZero_of_epi : ∀ b < a, ∀ (Y : A) (p : X ⟶ Y) [Epi p], 𝒮.supp b Y → IsZero Y

variable {𝒮}

theorem _root_.CategoryTheory.Limits.IsZero.hasStrictSupport {X : A} (hX : IsZero X) (a : S) :
    𝒮.HasStrictSupport X a where
  supp := (𝒮.supp a).prop_of_isZero hX
  isZero_of_mono _ _ _ i _ _ := IsZero.of_mono i hX
  isZero_of_epi _ _ _ p _ _ := IsZero.of_epi p hX

private theorem eq_zero_of_isZero_image {X Y : A} (f : X ⟶ Y) (h : IsZero (Abelian.image f)) :
    f = 0 := by
  rw [← Abelian.image.fac f, h.eq_of_src (Abelian.image.ι f) 0, comp_zero]

namespace HasStrictSupport

variable {X Y : A} {a b : S}

/-- If `X` has the strict support `a` and `Y` is supported in `b`, where `a` is not contained in
`b`, then every morphism from `Y` to `X` is zero. -/
theorem eq_zero_of_supp_source (hX : 𝒮.HasStrictSupport X a) (hY : 𝒮.supp b Y) (h : ¬ a ≤ b)
    (f : Y ⟶ X) : f = 0 := by
  have h1 : 𝒮.supp b (Abelian.image f) :=
    (𝒮.supp b).prop_of_epi (Abelian.factorThruImage f) hY
  have h2 : 𝒮.supp a (Abelian.image f) := (𝒮.supp a).prop_of_mono (Abelian.image.ι f) hX.supp
  exact eq_zero_of_isZero_image f (hX.isZero_of_mono (a ⊓ b) (inf_lt_left.2 h) _
    (Abelian.image.ι f) (𝒮.supp_inf_iff.2 ⟨h2, h1⟩))

/-- If `X` has the strict support `a` and `Y` is supported in `b`, where `a` is not contained in
`b`, then every morphism from `X` to `Y` is zero. -/
theorem eq_zero_of_supp_target (hX : 𝒮.HasStrictSupport X a) (hY : 𝒮.supp b Y) (h : ¬ a ≤ b)
    (f : X ⟶ Y) : f = 0 := by
  have h1 : 𝒮.supp b (Abelian.image f) := (𝒮.supp b).prop_of_mono (Abelian.image.ι f) hY
  have h2 : 𝒮.supp a (Abelian.image f) :=
    (𝒮.supp a).prop_of_epi (Abelian.factorThruImage f) hX.supp
  exact eq_zero_of_isZero_image f (hX.isZero_of_epi (a ⊓ b) (inf_lt_left.2 h) _
    (Abelian.factorThruImage f) (𝒮.supp_inf_iff.2 ⟨h2, h1⟩))

/-- **Morphisms between objects with different strict supports are zero.** -/
theorem hom_eq_zero (hX : 𝒮.HasStrictSupport X a) (hY : 𝒮.HasStrictSupport Y b) (h : a ≠ b)
    (f : X ⟶ Y) : f = 0 := by
  by_cases hab : a ≤ b
  · exact hY.eq_zero_of_supp_source hX.supp (fun hba => h (le_antisymm hab hba)) f
  · exact hX.eq_zero_of_supp_target hY.supp hab f

/-- A morphism to an object with strict support `a` is zero if its image is supported in some `b`
with `b < a`. -/
theorem eq_zero_of_supp_image (hY : 𝒮.HasStrictSupport Y a) (hb : b < a) (f : X ⟶ Y)
    (hf : 𝒮.supp b (Abelian.image f)) : f = 0 :=
  eq_zero_of_isZero_image f (hY.isZero_of_mono b hb _ (Abelian.image.ι f) hf)

/-- If a functor `ω` detects that the image of an endomorphism has a smaller support, it is faithful
on the endomorphisms of an object with strict support. -/
theorem eq_zero_of_map_eq_zero {C : Type*} [Category* C] [HasZeroMorphisms C] (ω : A ⥤ C)
    (hX : 𝒮.HasStrictSupport X a)
    (hω : ∀ f : X ⟶ X, ω.map f = 0 → ∃ b < a, 𝒮.supp b (Abelian.image f)) {f : X ⟶ X}
    (hf : ω.map f = 0) : f = 0 := by
  obtain ⟨b, hb, h⟩ := hω f hf
  exact hX.eq_zero_of_supp_image hb f h

theorem of_iso (hX : 𝒮.HasStrictSupport X a) (e : X ≅ Y) : 𝒮.HasStrictSupport Y a where
  supp := (𝒮.supp a).prop_of_iso e hX.supp
  isZero_of_mono b hb Z i _ hZ := hX.isZero_of_mono b hb Z (i ≫ e.inv) hZ
  isZero_of_epi b hb Z p _ hZ := hX.isZero_of_epi b hb Z (e.hom ≫ p) hZ

/-- An object with two different strict supports is zero. -/
theorem isZero_of_ne (h : 𝒮.HasStrictSupport X a) (h' : 𝒮.HasStrictSupport X b) (hab : a ≠ b) :
    IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (h.hom_eq_zero h' hab (𝟙 X))

/-- Strict support in terms of morphisms: `X` has the strict support `a` if and only if it is
supported in `a` and there are no nonzero morphisms between `X` and objects with smaller support. -/
theorem _root_.SupportFamily.hasStrictSupport_iff :
    𝒮.HasStrictSupport X a ↔ 𝒮.supp a X ∧ ∀ b < a, ∀ Y, 𝒮.supp b Y →
      (∀ f : Y ⟶ X, f = 0) ∧ ∀ f : X ⟶ Y, f = 0 := by
  refine ⟨fun h => ⟨h.supp, fun b hb Y hY => ⟨?_, ?_⟩⟩, fun h => ⟨h.1, ?_, ?_⟩⟩
  · exact h.eq_zero_of_supp_source hY hb.not_ge
  · exact h.eq_zero_of_supp_target hY hb.not_ge
  · intro b hb Y i _ hY
    exact IsZero.of_mono_eq_zero i ((h.2 b hb Y hY).1 i)
  · intro b hb Y p _ hY
    exact IsZero.of_epi_eq_zero p ((h.2 b hb Y hY).2 p)

/-- Finite sums of objects with strict support `a` have strict support `a`. -/
theorem biproduct {J : Type*} [Finite J] {X : J → A} (h : ∀ j, 𝒮.HasStrictSupport (X j) a) :
    𝒮.HasStrictSupport (⨁ X) a := by
  rw [hasStrictSupport_iff]
  refine ⟨𝒮.supp_biproduct fun j => (h j).supp, fun b hb Y hY => ⟨fun f => ?_, fun f => ?_⟩⟩
  · exact biproduct.hom_ext _ _ fun j => by
      rw [(h j).eq_zero_of_supp_source hY hb.not_ge (f ≫ biproduct.π X j), zero_comp]
  · exact biproduct.hom_ext' _ _ fun j => by
      rw [(h j).eq_zero_of_supp_target hY hb.not_ge (biproduct.ι X j ≫ f), comp_zero]

end HasStrictSupport

/-! ### Decompositions -/

/-- **A decomposition of `P` by strict support**: for every `a : S` a summand `obj a` with the
strict support `a`, with the inclusion `ι a` and the projection `π a`, such that `P` is the sum of
the summands for `a` in a finite set. The summands for all other `a` are zero, see
`SupportFamily.Decomposition.isZero_obj`. That the projections kill the other summands is not
required, since it follows from the strict supports, see `SupportFamily.Decomposition.ι_π_of_ne`. -/
structure Decomposition (𝒮 : SupportFamily A S) (P : A) where
  /-- The finite set of supports. -/
  support : Finset S
  /-- The summand with the strict support `a`. -/
  obj : S → A
  /-- The inclusion of the summand. -/
  ι (a : S) : obj a ⟶ P
  /-- The projection to the summand. -/
  π (a : S) : P ⟶ obj a
  hasStrictSupport (a : S) : 𝒮.HasStrictSupport (obj a) a
  ι_π_self (a : S) : ι a ≫ π a = 𝟙 (obj a)
  total : ∑ a ∈ support, π a ≫ ι a = 𝟙 P

namespace Decomposition

variable {P Q : A} (D : 𝒮.Decomposition P) (E : 𝒮.Decomposition Q)

attribute [reassoc (attr := simp)] ι_π_self

instance (a : S) : Mono (D.ι a) :=
  mono_of_mono_fac (D.ι_π_self a)

instance (a : S) : Epi (D.π a) :=
  epi_of_epi_fac (D.ι_π_self a)

/-- **Morphisms are diagonal**: a morphism between objects with a decomposition has no components
between summands with different supports. -/
theorem ι_comp_comp_π_eq_zero {a b : S} (h : a ≠ b) (f : P ⟶ Q) : D.ι a ≫ f ≫ E.π b = 0 :=
  (D.hasStrictSupport a).hom_eq_zero (E.hasStrictSupport b) h _

@[reassoc]
theorem ι_π_of_ne {a b : S} (h : a ≠ b) : D.ι a ≫ D.π b = 0 := by
  simpa using D.ι_comp_comp_π_eq_zero D h (𝟙 P)

/-- The summand of a support that does not occur is zero. -/
theorem isZero_obj {a : S} (ha : a ∉ D.support) : IsZero (D.obj a) := by
  refine IsZero.of_mono_eq_zero (D.ι a) ?_
  rw [← Category.comp_id (D.ι a), ← D.total, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun b hb => by
    rw [D.ι_π_of_ne_assoc (ne_of_mem_of_not_mem hb ha).symm, zero_comp]

/-- The sum in `SupportFamily.Decomposition.total` can be taken over a larger set. -/
theorem total_of_subset {s : Finset S} (hs : D.support ⊆ s) :
    ∑ a ∈ s, D.π a ≫ D.ι a = 𝟙 P := by
  rw [← D.total]
  refine (Finset.sum_subset hs fun a _ ha => ?_).symm
  rw [(D.isZero_obj ha).eq_of_src (D.ι a) 0, comp_zero]

/-- A morphism maps the summand with the support `a` to the summand with the support `a`. -/
@[reassoc]
theorem ι_comp (f : P ⟶ Q) (a : S) : D.ι a ≫ f = (D.ι a ≫ f ≫ E.π a) ≫ E.ι a := by
  conv_lhs => rw [← Category.comp_id f, ← E.total, Preadditive.comp_sum, Preadditive.comp_sum]
  have h (b : S) : D.ι a ≫ f ≫ E.π b ≫ E.ι b = (D.ι a ≫ f ≫ E.π b) ≫ E.ι b := by
    simp only [Category.assoc]
  rw [Finset.sum_eq_single a, h]
  · intro b _ hb
    rw [h, D.ι_comp_comp_π_eq_zero E hb.symm, zero_comp]
  · intro ha
    rw [h, (E.isZero_obj ha).eq_of_src (E.ι a) 0, comp_zero]

/-- A morphism commutes with the projections to the summands. -/
@[reassoc]
theorem comp_π (f : P ⟶ Q) (a : S) : f ≫ E.π a = D.π a ≫ D.ι a ≫ f ≫ E.π a := by
  conv_lhs => rw [← Category.id_comp f, ← D.total, Preadditive.sum_comp, Preadditive.sum_comp]
  have h (b : S) : ((D.π b ≫ D.ι b) ≫ f) ≫ E.π a = D.π b ≫ D.ι b ≫ f ≫ E.π a := by
    simp only [Category.assoc]
  rw [Finset.sum_eq_single a, h]
  · intro b _ hb
    rw [h, D.ι_comp_comp_π_eq_zero E hb, comp_zero]
  · intro ha
    rw [h, (D.isZero_obj ha).eq_of_tgt (D.π a) 0, zero_comp]

/-- A morphism is the sum of its diagonal components. -/
theorem eq_sum (f : P ⟶ Q) : f = ∑ a ∈ D.support, D.π a ≫ (D.ι a ≫ f ≫ E.π a) ≫ E.ι a := by
  conv_lhs => rw [← Category.id_comp f, ← D.total, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun a _ => by rw [Category.assoc, D.ι_comp E]

/-- Two decompositions of `P` have isomorphic summands. The isomorphism is compatible with the
inclusions and the projections. -/
@[simps]
def objIso (D D' : 𝒮.Decomposition P) (a : S) : D.obj a ≅ D'.obj a where
  hom := D.ι a ≫ D'.π a
  inv := D'.ι a ≫ D.π a
  hom_inv_id := by
    have h := D.ι_comp D' (𝟙 P) a
    rw [Category.id_comp, Category.comp_id] at h
    rw [← Category.assoc, ← h, D.ι_π_self]
  inv_hom_id := by
    have h := D'.ι_comp D (𝟙 P) a
    rw [Category.id_comp, Category.comp_id] at h
    rw [← Category.assoc, ← h, D'.ι_π_self]

@[reassoc]
theorem objIso_hom_ι (D D' : 𝒮.Decomposition P) (a : S) :
    (D.objIso D' a).hom ≫ D'.ι a = D.ι a := by
  simpa using (D.ι_comp D' (𝟙 P) a).symm

@[reassoc]
theorem π_objIso_hom (D D' : 𝒮.Decomposition P) (a : S) :
    D.π a ≫ (D.objIso D' a).hom = D'.π a := by
  simpa using (D.comp_π D' (𝟙 P) a).symm

/-- **The summands are unique as subobjects.** -/
theorem mk_ι_eq (D D' : 𝒮.Decomposition P) (a : S) :
    Subobject.mk (D.ι a) = Subobject.mk (D'.ι a) :=
  Subobject.mk_eq_mk_of_comm _ _ (D.objIso D' a) (D.objIso_hom_ι D' a)

/-- The projectors to the summands do not depend on the decomposition. -/
theorem π_ι_eq (D D' : 𝒮.Decomposition P) (a : S) : D.π a ≫ D.ι a = D'.π a ≫ D'.ι a := by
  rw [← D.objIso_hom_ι D' a, π_objIso_hom_assoc]

/-- **The endomorphism ring** of `P` is the product of the endomorphism rings of the summands. -/
def endEquiv : End P ≃+* ∀ a : D.support, End (D.obj a) where
  toFun f a := .of (D.ι a ≫ f.asHom ≫ D.π a)
  invFun g := .of (∑ a : D.support, D.π a ≫ (g a).asHom ≫ D.ι a)
  left_inv f := by
    ext
    conv_rhs => rw [D.eq_sum D f.asHom, ← Finset.sum_coe_sort]
  right_inv g := by
    funext a
    ext
    dsimp only
    rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      rw [Category.assoc, D.ι_π_of_ne_assoc (fun h => hb (Subtype.ext h.symm)), zero_comp]
    · exact fun h => absurd (Finset.mem_univ a) h
  map_mul' f g := by
    funext a
    ext
    change D.ι a ≫ (g.asHom ≫ f.asHom) ≫ D.π a =
      (D.ι a ≫ g.asHom ≫ D.π a) ≫ D.ι a ≫ f.asHom ≫ D.π a
    rw [← Category.assoc _ (D.ι a), ← D.ι_comp D g.asHom a, Category.assoc, Category.assoc]
  map_add' f g := by
    funext a
    ext
    change D.ι a ≫ (f.asHom + g.asHom) ≫ D.π a = D.ι a ≫ f.asHom ≫ D.π a + D.ι a ≫ g.asHom ≫ D.π a
    rw [Preadditive.add_comp, Preadditive.comp_add]

@[simp]
theorem endEquiv_apply_asHom (f : End P) (a : D.support) :
    (D.endEquiv f a).asHom = D.ι a ≫ f.asHom ≫ D.π a :=
  rfl

/-! ### The summands with support in a given element -/

section LE

open Classical in
/-- The sum of the summands with a support contained in `b`. -/
noncomputable abbrev le (b : S) : A :=
  ⨁ fun a : {a : D.support // (a : S) ≤ b} => D.obj a

open Classical in
/-- The inclusion of the sum of the summands with a support contained in `b`. -/
noncomputable def ιLE (b : S) : D.le b ⟶ P :=
  biproduct.desc fun a => D.ι a

open Classical in
/-- The projection to the sum of the summands with a support contained in `b`. -/
noncomputable def πLE (b : S) : P ⟶ D.le b :=
  biproduct.lift fun a => D.π a

theorem supp_le (b : S) : 𝒮.supp b (D.le b) :=
  𝒮.supp_biproduct fun a => 𝒮.supp_mono a.2 _ (D.hasStrictSupport a).supp

@[reassoc (attr := simp)]
theorem ιLE_πLE (b : S) : D.ιLE b ≫ D.πLE b = 𝟙 (D.le b) := by
  classical
  refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun a' => ?_
  rw [ιLE, πLE, Category.assoc, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc,
    Category.comp_id]
  by_cases h : a = a'
  · subst h
    rw [D.ι_π_self, biproduct.ι_π_self]
  · rw [biproduct.ι_π_ne _ h, D.ι_π_of_ne fun h' => h (Subtype.ext (Subtype.ext h'))]

instance (b : S) : Mono (D.ιLE b) :=
  mono_of_mono_fac (D.ιLE_πLE b)

instance (b : S) : Epi (D.πLE b) :=
  epi_of_epi_fac (D.ιLE_πLE b)

open Classical in
theorem πLE_ιLE (b : S) : D.πLE b ≫ D.ιLE b = ∑ a ∈ D.support with a ≤ b, D.π a ≫ D.ι a := by
  rw [πLE, ιLE, biproduct.lift_desc, Finset.sum_filter, ← Finset.sum_coe_sort D.support,
    ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) fun a : D.support => D.π (a : S) ≫ D.ι a).symm

/-- Every morphism to `P` from an object supported in `b` factors through the sum of the summands
with support in `b`. -/
theorem comp_πLE_ιLE {b : S} {B : A} (hB : 𝒮.supp b B) (f : B ⟶ P) :
    f ≫ D.πLE b ≫ D.ιLE b = f := by
  classical
  conv_rhs => rw [← Category.comp_id f, ← D.total, Preadditive.comp_sum]
  rw [πLE_ιLE, Preadditive.comp_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rfl
  · rw [← Category.assoc, (D.hasStrictSupport a).eq_zero_of_supp_source hB h (f ≫ D.π a),
      zero_comp]

/-- Every morphism from `P` to an object supported in `b` factors through the sum of the summands
with support in `b`. -/
theorem πLE_ιLE_comp {b : S} {B : A} (hB : 𝒮.supp b B) (f : P ⟶ B) :
    D.πLE b ≫ D.ιLE b ≫ f = f := by
  classical
  conv_rhs => rw [← Category.id_comp f, ← D.total, Preadditive.sum_comp]
  rw [← Category.assoc, πLE_ιLE, Preadditive.sum_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rfl
  · rw [Category.assoc, (D.hasStrictSupport a).eq_zero_of_supp_target hB h (D.ι a ≫ f),
      comp_zero]

/-- **The largest subobject with support in `b`**: composition with the inclusion of the sum of the
summands with support in `b` is a bijection on the morphisms from objects supported in `b`. -/
theorem isColocal_ιLE (b : S) : (𝒮.supp b).isColocal (D.ιLE b) := fun _ hB =>
  ⟨fun _ _ h => (cancel_mono (D.ιLE b)).1 h,
    fun f => ⟨f ≫ D.πLE b, by simpa using D.comp_πLE_ιLE hB f⟩⟩

/-- **The largest quotient with support in `b`**: composition with the projection to the sum of the
summands with support in `b` is a bijection on the morphisms to objects supported in `b`. -/
theorem isLocal_πLE (b : S) : (𝒮.supp b).isLocal (D.πLE b) := fun _ hB =>
  ⟨fun _ _ h => (cancel_epi (D.πLE b)).1 h, fun f => ⟨D.ιLE b ≫ f, D.πLE_ιLE_comp hB f⟩⟩

variable {b : S} {B B' : A} {u : B ⟶ P} {v : P ⟶ B'}

/-- An object with a universal morphism to `P` from the objects supported in `b` is isomorphic to
the sum of the summands with support in `b`. -/
theorem isIso_comp_πLE (hB : 𝒮.supp b B) (hu : (𝒮.supp b).isColocal u) :
    IsIso (u ≫ D.πLE b) := by
  rw [← (𝒮.supp b).isColocal_iff_isIso _ hB (D.supp_le b)]
  refine (𝒮.supp b).isColocal.of_postcomp _ (D.ιLE b) (D.isColocal_ιLE b) ?_
  rwa [Category.assoc, D.comp_πLE_ιLE hB]

/-- An object with a universal morphism from `P` to the objects supported in `b` is isomorphic to
the sum of the summands with support in `b`. -/
theorem isIso_ιLE_comp (hB' : 𝒮.supp b B') (hv : (𝒮.supp b).isLocal v) :
    IsIso (D.ιLE b ≫ v) := by
  rw [← (𝒮.supp b).isLocal_iff_isIso _ (D.supp_le b) hB']
  refine (𝒮.supp b).isLocal.of_precomp (D.πLE b) _ (D.isLocal_πLE b) ?_
  rwa [D.πLE_ιLE_comp hB']

include D in
/-- Let `u : B ⟶ P` be universal for the morphisms from objects supported in `b`, and `v : P ⟶ B'`
for the morphisms to objects supported in `b`. If `P` has a decomposition by strict support, the
composition `u ≫ v` is an isomorphism. -/
theorem isIso_comp (hB : 𝒮.supp b B) (hu : (𝒮.supp b).isColocal u) (hB' : 𝒮.supp b B')
    (hv : (𝒮.supp b).isLocal v) : IsIso (u ≫ v) := by
  have := D.isIso_comp_πLE hB hu
  have := D.isIso_ιLE_comp hB' hv
  have h : u ≫ v = (u ≫ D.πLE b) ≫ D.ιLE b ≫ v := by
    rw [Category.assoc, D.πLE_ιLE_comp hB']
  rw [h]
  infer_instance

/-- The image of a universal morphism `u : B ⟶ P` from the objects supported in `b` is the sum of
the summands with support in `b`. -/
theorem imageSubobject_eq (hB : 𝒮.supp b B) (hu : (𝒮.supp b).isColocal u) :
    imageSubobject u = Subobject.mk (D.ιLE b) := by
  have := D.isIso_comp_πLE hB hu
  have h : u = (u ≫ D.πLE b) ≫ D.ιLE b := by rw [Category.assoc, D.comp_πLE_ιLE hB]
  rw [h, imageSubobject_iso_comp, imageSubobject_mono]

/-- If no other support of `P` is contained in `b`, then the sum of the summands with support in `b`
is the summand with the support `b`. -/
theorem πLE_ιLE_of_minimal (h : ∀ a ∈ D.support, a ≤ b → a = b) :
    D.πLE b ≫ D.ιLE b = D.π b ≫ D.ι b := by
  classical
  rw [πLE_ιLE, Finset.sum_filter, Finset.sum_eq_single b, ite_eq_left le_rfl]
  · exact fun a ha hab => ite_eq_right fun h' => hab (h a ha h')
  · intro hb
    rw [ite_eq_left le_rfl, (D.isZero_obj hb).eq_of_src (D.ι b) 0, comp_zero]

/-- If no other support of `P` is contained in `b`, then the summand with the support `b` is the
largest subobject of `P` with support in `b`. -/
theorem mk_ιLE_of_minimal (h : ∀ a ∈ D.support, a ≤ b → a = b) :
    Subobject.mk (D.ιLE b) = Subobject.mk (D.ι b) := by
  refine le_antisymm (Subobject.mk_le_mk_of_comm (D.ιLE b ≫ D.π b) ?_)
    (Subobject.mk_le_mk_of_comm (D.ι b ≫ D.πLE b) ?_)
  · rw [Category.assoc, ← D.πLE_ιLE_of_minimal h, ιLE_πLE_assoc]
  · rw [Category.assoc, D.comp_πLE_ιLE (D.hasStrictSupport b).supp]

/-- **The summand at a smallest support** `b` is the image of the universal morphism `u : B ⟶ P`
from the objects supported in `b`. -/
theorem imageSubobject_eq_of_minimal (h : ∀ a ∈ D.support, a ≤ b → a = b) (hB : 𝒮.supp b B)
    (hu : (𝒮.supp b).isColocal u) : imageSubobject u = Subobject.mk (D.ι b) := by
  rw [D.imageSubobject_eq hB hu, D.mk_ιLE_of_minimal h]

end LE

/-! ### Construction of decompositions -/

open Classical in
/-- A finite direct sum of objects with strict supports has a decomposition: summands with the same
support are added. -/
noncomputable def ofBiproduct {J : Type*} [Fintype J] {X : J → A} {a : J → S}
    (h : ∀ j, 𝒮.HasStrictSupport (X j) (a j)) (e : ⨁ X ≅ P) : 𝒮.Decomposition P where
  support := Finset.univ.image a
  obj b := ⨁ fun j : {j // a j = b} => X j
  ι b := biproduct.desc (fun j => biproduct.ι X j) ≫ e.hom
  π b := e.inv ≫ biproduct.lift fun j => biproduct.π X j
  hasStrictSupport b := HasStrictSupport.biproduct fun j => by
    have h1 := h j
    rwa [j.2] at h1
  ι_π_self b := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun j' => ?_
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, e.hom_inv_id_assoc,
      biproduct.lift_π, biproduct.ι_desc_assoc, Category.comp_id]
    by_cases hj : j = j'
    · subst hj
      rw [biproduct.ι_π_self, biproduct.ι_π_self]
    · rw [biproduct.ι_π_ne _ hj, biproduct.ι_π_ne _ fun h' => hj (Subtype.ext h')]
  total := by
    have h1 (b : S) : (e.inv ≫ biproduct.lift fun j : {j // a j = b} => biproduct.π X j) ≫
        (biproduct.desc fun j : {j // a j = b} => biproduct.ι X j) ≫ e.hom =
          e.inv ≫ (∑ j with a j = b, biproduct.π X j ≫ biproduct.ι X j) ≫ e.hom := by
      rw [Category.assoc, biproduct.lift_desc_assoc,
        Finset.sum_subtype (p := fun j => a j = b) _ (by simp)
          fun j => biproduct.π X j ≫ biproduct.ι X j]
    simp_rw [h1]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
      Finset.sum_fiberwise_of_maps_to fun j _ => Finset.mem_image_of_mem a (Finset.mem_univ j),
      biproduct.total, Category.id_comp, e.inv_hom_id]

/-- The direct sum of the summands is isomorphic to `P`. -/
@[simps]
noncomputable def iso : (⨁ fun a : D.support => D.obj a) ≅ P where
  hom := biproduct.desc fun a => D.ι a
  inv := biproduct.lift fun a => D.π a
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun a' => ?_
    rw [Category.assoc, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.comp_id]
    by_cases h : a = a'
    · subst h
      rw [D.ι_π_self, biproduct.ι_π_self]
    · rw [biproduct.ι_π_ne _ h, D.ι_π_of_ne fun h' => h (Subtype.ext h')]
  inv_hom_id := by
    rw [biproduct.lift_desc, Finset.sum_coe_sort D.support fun a => D.π a ≫ D.ι a, D.total]

/-- The image of a decomposition under an additive functor that maps the summand with the strict
support `a` to an object with the strict support `r a`. -/
noncomputable def map {A' : Type*} [Category* A'] [Abelian A'] {S' : Type*} [SemilatticeInf S']
    {𝒮' : SupportFamily A' S'} (F : A ⥤ A') [F.Additive] (r : S → S')
    (h : ∀ a ∈ D.support, 𝒮'.HasStrictSupport (F.obj (D.obj a)) (r a)) :
    𝒮'.Decomposition (F.obj P) :=
  let b : Bicone fun a : D.support => F.obj (D.obj a) :=
    { pt := F.obj P
      π a := F.map (D.π a)
      ι a := F.map (D.ι a)
      ι_π a a' := by
        rw [← F.map_comp]
        split_ifs with hab
        · subst hab
          rw [D.ι_π_self, F.map_id, eqToHom_refl]
        · rw [D.ι_π_of_ne fun h' => hab (Subtype.ext h'), F.map_zero] }
  have hb : b.IsBilimit := isBilimitOfTotal b <| by
    simp_rw [b, ← F.map_comp]
    rw [← F.map_sum, Finset.sum_coe_sort D.support fun a => D.π a ≫ D.ι a, D.total, F.map_id]
  ofBiproduct (J := D.support) (fun a => h a a.2) (biproduct.uniqueUpToIso _ hb).symm

end Decomposition

end SupportFamily
