/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.StrictSupport
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Strict support: a disc with one singular point

For a small category `J` and an abelian category `B` the functors `J ⥤ B` that vanish outside a set
of objects form a family of supports. As an example we study the functors from the free category on
the quiver with two vertices `ψ`, `φ` and two arrows `can : ψ → φ`, `var : φ → ψ`. These are the
diagrams `E → F → E` with two arbitrary morphisms. If `1 + var ∘ can` is invertible, they describe
perverse sheaves on a disc that are local systems outside the origin. There are two supports, the
origin (`E = 0`) and the disc.

## Main definitions

* `functorSupport J B`: the family of supports on `J ⥤ B` indexed by the sets of objects.
* `NearbyVanishing.support B`: the family with the two supports `false` (the origin) and `true`
  (the disc).

## Main results

* `NearbyVanishing.hasStrictSupport_false_iff`, `NearbyVanishing.hasStrictSupport_true_iff`:
  a diagram has the origin as strict support if and only if `E = 0`, and the disc if and only if
  `can` is an epimorphism and `var` is a monomorphism.
* `NearbyVanishing.nonempty_decomposition_iff`: a diagram is a sum of diagrams with strict support
  if and only if the composition `ker var → F → coker can` is an isomorphism.
* `NearbyVanishing.nonempty_decomposition_iff_isCompl`: for vector spaces this says that `F` is the
  direct sum of the image of `can` and the kernel of `var`.
* `NearbyVanishing.Example`: diagrams of rational vector spaces with and without a decomposition.

## References

* A. Beilinson, *How to glue perverse sheaves*, in: K-theory, arithmetic and geometry, Lecture Notes
  in Mathematics 1289 (1987), for the description of perverse sheaves by such diagrams.
-/

open CategoryTheory Limits

/-! ### Functors that vanish outside a set of objects -/

section FunctorSupport

variable (J : Type*) [Category* J] (B : Type*) [Category* B] [Abelian B]

private theorem isZero_whiskeringLeft_iff (T : Set J) (F : J ⥤ B) :
    IsZero (((Functor.whiskeringLeft _ _ B).obj (ObjectProperty.ι (· ∉ T))).obj F) ↔
      ∀ j ∉ T, IsZero (F.obj j) :=
  (Functor.isZero_iff _).trans ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.1 j.2⟩

/-- **The support of a functor**: a functor `F : J ⥤ B` is supported in a set `T` of objects of `J`
if `F` vanishes at all objects outside `T`. -/
noncomputable def functorSupport : SupportFamily (J ⥤ B) (Set J) :=
  .ofExact (fun T => (Functor.whiskeringLeft _ _ B).obj (ObjectProperty.ι (· ∉ T))) fun T T' F => by
    simp only [isZero_whiskeringLeft_iff, Set.mem_inter_iff, not_and_or]
    exact ⟨fun h => ⟨fun j hj => h j (.inl hj), fun j hj => h j (.inr hj)⟩,
      fun h j hj => hj.elim (h.1 j) (h.2 j)⟩

variable {J B}

theorem functorSupport_supp_iff {T : Set J} {F : J ⥤ B} :
    (functorSupport J B).supp T F ↔ ∀ j ∉ T, IsZero (F.obj j) :=
  isZero_whiskeringLeft_iff J B T F

end FunctorSupport

/-! ### Diagrams on the quiver with two vertices and two arrows -/

namespace NearbyVanishing

/-- The two vertices of the quiver. -/
inductive Vertex : Type
  | psi
  | phi

/-- The two arrows of the quiver. -/
inductive Arrow : Vertex → Vertex → Type
  | can : Arrow .psi .phi
  | var : Arrow .phi .psi

instance : Quiver Vertex := ⟨Arrow⟩

/-- The free category on the quiver. -/
abbrev Index : Type := Paths Vertex

/-- The vertex for the nearby cycles. -/
def ψ : Index := Vertex.psi

/-- The vertex for the vanishing cycles. -/
def φ : Index := Vertex.phi

/-- The arrow from the nearby to the vanishing cycles. -/
def can : ψ ⟶ φ := Quiver.Hom.toPath Arrow.can

/-- The arrow from the vanishing to the nearby cycles. -/
def var : φ ⟶ ψ := Quiver.Hom.toPath Arrow.var

section Category

variable {B : Type*} [Category* B]

/-- The diagram given by two morphisms `c : E ⟶ F` and `v : F ⟶ E`. -/
def diagram {E F : B} (c : E ⟶ F) (v : F ⟶ E) : Index ⥤ B :=
  Paths.lift
    { obj := fun | .psi => E | .phi => F
      map := fun | .can => c | .var => v }

variable {E F : B} (c : E ⟶ F) (v : F ⟶ E)

@[simp]
theorem diagram_obj_ψ : (diagram c v).obj ψ = E := rfl

@[simp]
theorem diagram_obj_φ : (diagram c v).obj φ = F := rfl

@[simp]
theorem diagram_map_can : (diagram c v).map can = c :=
  Paths.lift_toPath _ _

@[simp]
theorem diagram_map_var : (diagram c v).map var = v :=
  Paths.lift_toPath _ _

variable {P Q : Index ⥤ B}

/-- The components of `NearbyVanishing.homMk`. -/
def homApp (a : P.obj ψ ⟶ Q.obj ψ) (b : P.obj φ ⟶ Q.obj φ) : ∀ i : Index, P.obj i ⟶ Q.obj i
  | .psi => a
  | .phi => b

/-- A morphism of diagrams is given by two morphisms that commute with `can` and `var`. -/
def homMk (a : P.obj ψ ⟶ Q.obj ψ) (b : P.obj φ ⟶ Q.obj φ)
    (hc : P.map can ≫ b = a ≫ Q.map can) (hv : P.map var ≫ a = b ≫ Q.map var) : P ⟶ Q where
  app := homApp a b
  naturality {i j} f := by
    refine Paths.induction (P := fun {i j} f => P.map f ≫ homApp a b j = homApp a b i ≫ Q.map f)
      ?_ ?_ f
    · intro i
      rw [P.map_id, Q.map_id, Category.id_comp, Category.comp_id]
    · intro i j k f g h
      have hg : P.map ((Paths.of Vertex).map g) ≫ homApp a b ((Paths.of Vertex).obj k) =
          homApp a b ((Paths.of Vertex).obj j) ≫ Q.map ((Paths.of Vertex).map g) :=
        match g with
        | .can => hc
        | .var => hv
      rw [P.map_comp, Q.map_comp, Category.assoc, hg, ← Category.assoc, h, Category.assoc]

@[simp]
theorem homMk_app_ψ (a : P.obj ψ ⟶ Q.obj ψ) (b : P.obj φ ⟶ Q.obj φ) (hc hv) :
    (homMk a b hc hv).app ψ = a := rfl

@[simp]
theorem homMk_app_φ (a : P.obj ψ ⟶ Q.obj ψ) (b : P.obj φ ⟶ Q.obj φ) (hc hv) :
    (homMk a b hc hv).app φ = b := rfl

theorem hom_ext {f g : P ⟶ Q} (h : f.app ψ = g.app ψ) (h' : f.app φ = g.app φ) : f = g := by
  ext i
  exact match i with
    | .psi => h
    | .phi => h'

end Category

/-! ### The two supports -/

section Support

variable (B : Type*) [Category* B] [Abelian B]

/-- The closed subsets of the disc as sets of vertices: the origin `false` corresponds to the vertex
`φ`, the disc `true` to both vertices. -/
def closedSet : InfHom Bool (Set Index) where
  toFun b := {i | i = φ ∨ b}
  map_inf' a b := by
    ext i
    cases a <;> cases b <;> simp

/-- The family of supports with the two elements `false` (the origin) and `true` (the disc). -/
noncomputable def support : SupportFamily (Index ⥤ B) Bool :=
  (functorSupport Index B).comap closedSet

variable {B}

theorem support_false_iff {P : Index ⥤ B} : (support B).supp false P ↔ IsZero (P.obj ψ) := by
  refine functorSupport_supp_iff.trans ⟨fun h => h ψ (by simp [closedSet, ψ, φ]), fun h i hi => ?_⟩
  exact match i, hi with
    | .psi, _ => h
    | .phi, hi => absurd (Or.inl rfl) hi

theorem support_true (P : Index ⥤ B) : (support B).supp true P :=
  functorSupport_supp_iff.2 fun _ hi => absurd (Or.inr rfl) hi

variable (P : Index ⥤ B)

open ZeroObject

/-- The object `0 → F → 0` supported in the origin. -/
noncomputable abbrev skyscraper (F : B) : Index ⥤ B :=
  diagram (0 : (0 : B) ⟶ F) 0

theorem support_skyscraper (F : B) : (support B).supp false (skyscraper F) :=
  support_false_iff.2 (isZero_zero B)

/-- The kernel of `var` gives a morphism to `P` from an object supported in the origin. -/
noncomputable def fromKernel : skyscraper (kernel (P.map var)) ⟶ P :=
  homMk 0 (kernel.ι (P.map var)) ((isZero_zero B).eq_of_src _ _)
    (comp_zero.trans (kernel.condition _).symm)

/-- The cokernel of `can` gives a morphism from `P` to an object supported in the origin. -/
noncomputable def toCokernel : P ⟶ skyscraper (cokernel (P.map can)) :=
  homMk 0 (cokernel.π (P.map can)) ((cokernel.condition _).trans zero_comp.symm)
    ((isZero_zero B).eq_of_tgt _ _)

/-- The morphism from the kernel of `var` is universal for the morphisms to `P` from objects
supported in the origin. -/
theorem isColocal_fromKernel : ((support B).supp false).isColocal (fromKernel P) := by
  intro Z hZ
  have hZ' := support_false_iff.1 hZ
  refine ⟨fun g g' h => hom_ext (hZ'.eq_of_src _ _) ?_, fun f => ?_⟩
  · have h1 := NatTrans.congr_app h φ
    exact (cancel_mono (kernel.ι (P.map var))).1 h1
  · have h1 : f.app φ ≫ P.map var = 0 := by
      rw [← f.naturality, hZ'.eq_of_tgt (Z.map var) 0, zero_comp]
    exact ⟨homMk 0 (kernel.lift _ (f.app φ) h1) (hZ'.eq_of_src _ _) ((isZero_zero B).eq_of_tgt _ _),
      hom_ext (hZ'.eq_of_src _ _) (kernel.lift_ι _ _ _)⟩

/-- The morphism to the cokernel of `can` is universal for the morphisms from `P` to objects
supported in the origin. -/
theorem isLocal_toCokernel : ((support B).supp false).isLocal (toCokernel P) := by
  intro Z hZ
  have hZ' := support_false_iff.1 hZ
  refine ⟨fun g g' h => hom_ext (hZ'.eq_of_tgt _ _) ?_, fun f => ?_⟩
  · have h1 := NatTrans.congr_app h φ
    exact (cancel_epi (cokernel.π (P.map can))).1 h1
  · have h1 : P.map can ≫ f.app φ = 0 := by
      rw [f.naturality, hZ'.eq_of_src (Z.map can) 0, comp_zero]
    exact ⟨homMk 0 (cokernel.desc _ (f.app φ) h1) ((isZero_zero B).eq_of_src _ _)
      (hZ'.eq_of_tgt _ _),
      hom_ext (hZ'.eq_of_tgt _ _) (cokernel.π_desc _ _ _)⟩

variable {P}

/-- A diagram has the origin as strict support if and only if the object at `ψ` is zero. -/
theorem hasStrictSupport_false_iff :
    (support B).HasStrictSupport P false ↔ IsZero (P.obj ψ) := by
  rw [← support_false_iff]
  exact ⟨fun h => h.supp, fun h => ⟨h, fun b hb => absurd hb (by simp),
    fun b hb => absurd hb (by simp)⟩⟩

/-- There are no nonzero morphisms to `P` from objects supported in the origin if and only if `var`
is a monomorphism. -/
theorem mono_var_iff :
    Mono (P.map var) ↔ ∀ Y, (support B).supp false Y → ∀ f : Y ⟶ P, f = 0 := by
  refine ⟨fun h Y hY f => ?_, fun h => ?_⟩
  · obtain ⟨g, rfl⟩ := (isColocal_fromKernel P Y hY).2 f
    have h1 : fromKernel P = 0 := hom_ext rfl (kernel.ι_of_mono _)
    exact (congrArg (g ≫ ·) h1).trans comp_zero
  · exact Preadditive.mono_of_kernel_zero
      (NatTrans.congr_app (h _ (support_skyscraper _) (fromKernel P)) φ)

/-- There are no nonzero morphisms from `P` to objects supported in the origin if and only if `can`
is an epimorphism. -/
theorem epi_can_iff :
    Epi (P.map can) ↔ ∀ Y, (support B).supp false Y → ∀ f : P ⟶ Y, f = 0 := by
  refine ⟨fun h Y hY f => ?_, fun h => ?_⟩
  · obtain ⟨g, rfl⟩ := (isLocal_toCokernel P Y hY).2 f
    have h1 : toCokernel P = 0 := hom_ext rfl (cokernel.π_of_epi _)
    exact (congrArg (· ≫ g) h1).trans zero_comp
  · exact Preadditive.epi_of_cokernel_zero
      (NatTrans.congr_app (h _ (support_skyscraper _) (toCokernel P)) φ)

/-- A diagram has the disc as strict support if and only if `can` is an epimorphism and `var` is a
monomorphism. -/
theorem hasStrictSupport_true_iff :
    (support B).HasStrictSupport P true ↔ Epi (P.map can) ∧ Mono (P.map var) := by
  rw [epi_can_iff, mono_var_iff, SupportFamily.hasStrictSupport_iff]
  refine ⟨fun h => ⟨fun Y hY => (h.2 false (by simp) Y hY).2,
    fun Y hY => (h.2 false (by simp) Y hY).1⟩, fun h => ⟨support_true P, fun b hb Y hY => ?_⟩⟩
  obtain rfl : b = false := by simpa using hb.ne
  exact ⟨h.2 Y hY, h.1 Y hY⟩

/-- An endomorphism of a diagram with the disc as strict support is zero if it is zero at the vertex
`ψ`. -/
theorem eq_zero_of_app_ψ_eq_zero (hP : (support B).HasStrictSupport P true) {f : P ⟶ P}
    (hf : f.app ψ = 0) : f = 0 := by
  refine hP.eq_zero_of_map_eq_zero ((evaluation Index B).obj ψ) (fun g hg => ?_) hf
  refine ⟨false, by simp, support_false_iff.2 ?_⟩
  have h1 : (Abelian.factorThruImage g).app ψ ≫ (Abelian.image.ι g).app ψ = 0 := by
    rw [← NatTrans.comp_app, Abelian.image.fac]
    exact hg
  have h2 : Epi ((Abelian.factorThruImage g).app ψ) :=
    inferInstanceAs (Epi (((evaluation Index B).obj ψ).map (Abelian.factorThruImage g)))
  have h3 : Mono ((Abelian.image.ι g).app ψ) :=
    inferInstanceAs (Mono (((evaluation Index B).obj ψ).map (Abelian.image.ι g)))
  exact IsZero.of_mono_eq_zero _ (zero_of_epi_comp _ h1)

/-! ### Decompositions -/

/-- The diagram `E → im can → E` for a diagram `E → F → E`. -/
noncomputable abbrev imageDiagram (P : Index ⥤ B) : Index ⥤ B :=
  diagram (Abelian.factorThruImage (P.map can)) (Abelian.image.ι (P.map can) ≫ P.map var)

/-- If the composition `ker var → F → coker can` is an isomorphism, the diagram `E → F → E` is the
sum of `E → im can → E` and `0 → ker var → 0`. -/
noncomputable def decompositionOfIsIso (P : Index ⥤ B)
    [IsIso (kernel.ι (P.map var) ≫ cokernel.π (P.map can))] : (support B).Decomposition P :=
  let θ := kernel.ι (P.map var) ≫ cokernel.π (P.map can)
  -- the projector of `F` to the kernel of `var`
  let e : P.obj φ ⟶ kernel (P.map var) := cokernel.π (P.map can) ≫ inv θ
  have he : kernel.ι (P.map var) ≫ e = 𝟙 _ := by
    rw [← Category.assoc]
    exact IsIso.hom_inv_id θ
  have hc : P.map can ≫ e = 0 := by rw [cokernel.condition_assoc, zero_comp]
  have hv : e ≫ kernel.ι (P.map var) ≫ P.map var = 0 := by rw [kernel.condition, comp_zero]
  -- the projection of `F` to the image of `can`
  let r : P.obj φ ⟶ Abelian.image (P.map can) :=
    kernel.lift _ (𝟙 _ - e ≫ kernel.ι (P.map var)) <| by
      have h1 : inv θ ≫ kernel.ι (P.map var) ≫ cokernel.π (P.map can) = 𝟙 _ := IsIso.inv_hom_id θ
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, h1,
        Category.comp_id, sub_self]
  have hr : r ≫ Abelian.image.ι (P.map can) = 𝟙 _ - e ≫ kernel.ι (P.map var) :=
    kernel.lift_ι _ _ _
  have hcr : P.map can ≫ r = Abelian.factorThruImage (P.map can) := by
    rw [← cancel_mono (Abelian.image.ι (P.map can)), Category.assoc, hr, Abelian.image.fac,
      Preadditive.comp_sub, Category.comp_id, reassoc_of% hc, zero_comp, sub_zero]
  have hιe : Abelian.image.ι (P.map can) ≫ e = 0 := by
    rw [← Category.assoc, kernel.condition, zero_comp]
  have hιr : Abelian.image.ι (P.map can) ≫ r = 𝟙 _ := by
    rw [← cancel_mono (Abelian.image.ι (P.map can)), Category.assoc, hr, Preadditive.comp_sub,
      Category.comp_id, Category.id_comp, reassoc_of% hιe, zero_comp, sub_zero]
  have hcan : P.map can ≫ r = 𝟙 _ ≫ (imageDiagram P).map can := by
    rw [hcr, diagram_map_can]
    exact (Category.id_comp _).symm
  have hvar : P.map var ≫ 𝟙 _ = r ≫ (imageDiagram P).map var := by
    have h1 : r ≫ Abelian.image.ι (P.map can) ≫ P.map var = P.map var := by
      rw [reassoc_of% hr, Preadditive.sub_comp, Category.assoc, hv, sub_zero, Category.id_comp]
    rw [diagram_map_var]
    exact (Category.comp_id _).trans h1.symm
  have hmono : Mono (Abelian.image.ι (P.map can) ≫ P.map var) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg => ?_
    rw [← Category.assoc] at hg
    have h1 : kernel.lift _ _ hg ≫ θ = 0 := by
      rw [← Category.assoc, kernel.lift_ι, Category.assoc, kernel.condition, comp_zero]
    have h2 : kernel.lift _ _ hg = 0 := by rwa [← cancel_mono θ, zero_comp]
    rw [← cancel_mono (Abelian.image.ι (P.map can)), zero_comp, ← kernel.lift_ι (P.map var) _ hg,
      h2, zero_comp]
  { support := Finset.univ
    obj := fun
      | false => skyscraper (kernel (P.map var))
      | true => imageDiagram P
    ι := fun
      | false => fromKernel P
      | true => homMk (𝟙 _) (Abelian.image.ι (P.map can)) (by simp) (by simp)
    π := fun
      | false => homMk 0 e (hc.trans zero_comp.symm) ((isZero_zero B).eq_of_tgt _ _)
      | true => homMk (𝟙 _) r hcan hvar
    hasStrictSupport := fun
      | false => hasStrictSupport_false_iff.2 (isZero_zero B)
      | true => hasStrictSupport_true_iff.2 <| by
          rw [diagram_map_can, diagram_map_var]
          exact ⟨inferInstanceAs (Epi (Abelian.factorThruImage (P.map can))), hmono⟩
    ι_π_self := fun
      | false => hom_ext ((isZero_zero B).eq_of_src _ _) he
      | true => hom_ext (Category.comp_id _) hιr
    total := by
      rw [Fintype.sum_bool]
      refine hom_ext ?_ ?_
      · change 𝟙 _ ≫ 𝟙 _ + (0 : P.obj ψ ⟶ (0 : B)) ≫ 0 = 𝟙 (P.obj ψ)
        rw [comp_zero, add_zero, Category.comp_id]
      · change r ≫ Abelian.image.ι (P.map can) + e ≫ kernel.ι (P.map var) = 𝟙 (P.obj φ)
        rw [hr, sub_add_cancel] }

/-- **Criterion for a decomposition by strict support**: the diagram `E → F → E` is the sum of a
diagram with the disc as strict support and a diagram with the origin as strict support if and only
if the composition `ker var → F → coker can` is an isomorphism. -/
theorem nonempty_decomposition_iff (P : Index ⥤ B) :
    Nonempty ((support B).Decomposition P) ↔
      IsIso (kernel.ι (P.map var) ≫ cokernel.π (P.map can)) := by
  refine ⟨fun ⟨D⟩ => ?_, fun _ => ⟨decompositionOfIsIso P⟩⟩
  have h := D.isIso_comp (support_skyscraper _) (isColocal_fromKernel P) (support_skyscraper _)
    (isLocal_toCokernel P)
  exact (inferInstance : IsIso ((fromKernel P ≫ toCokernel P).app φ))

/-- The criterion for the disc as strict support for the diagram given by two morphisms. -/
theorem hasStrictSupport_diagram_iff {E F : B} {c : E ⟶ F} {v : F ⟶ E} :
    (support B).HasStrictSupport (diagram c v) true ↔ Epi c ∧ Mono v := by
  rw [hasStrictSupport_true_iff, diagram_map_can, diagram_map_var]
  rfl

/-- An additive functor that preserves monomorphisms and epimorphisms, applied to the objects of a
diagram, maps a decomposition by strict support to a decomposition by strict support. -/
noncomputable def mapDecomposition {B' : Type*} [Category* B'] [Abelian B'] (G : B ⥤ B')
    [G.Additive] [G.PreservesMonomorphisms] [G.PreservesEpimorphisms]
    (D : (support B).Decomposition P) : (support B').Decomposition (P ⋙ G) :=
  D.map ((Functor.whiskeringRight Index B B').obj G) id fun
    | false, _ => hasStrictSupport_false_iff.2 <|
        G.map_isZero (hasStrictSupport_false_iff.1 (D.hasStrictSupport false))
    | true, _ => hasStrictSupport_true_iff.2 <| by
        obtain ⟨h, h'⟩ := hasStrictSupport_true_iff.1 (D.hasStrictSupport true)
        exact ⟨inferInstanceAs (Epi (G.map ((D.obj true).map can))),
          inferInstanceAs (Mono (G.map ((D.obj true).map var)))⟩

end Support

/-! ### Vector spaces -/

section Module

universe w

variable {k : Type w} [Field k]

/-- **Criterion for a decomposition**, for vector spaces: the diagram `E → F → E` is a sum of
diagrams with strict support if and only if `F` is the direct sum of the image of `can` and the
kernel of `var`. -/
theorem nonempty_decomposition_iff_isCompl (P : Index ⥤ ModuleCat.{w} k) :
    Nonempty ((support (ModuleCat k)).Decomposition P) ↔
      IsCompl (LinearMap.range (P.map can).hom) (LinearMap.ker (P.map var).hom) := by
  rw [nonempty_decomposition_iff]
  -- the composition as a map from the kernel to the quotient by the range
  let g := (LinearMap.range (P.map can).hom).mkQ ∘ₗ (LinearMap.ker (P.map var).hom).subtype
  have hg : kernel.ι (P.map var) ≫ cokernel.π (P.map can) =
      (ModuleCat.kernelIsoKer (P.map var)).hom ≫ ModuleCat.ofHom g ≫
        (ModuleCat.cokernelIsoRangeQuotient (P.map can)).inv := by
    rw [ModuleCat.ofHom_comp, Category.assoc, ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv,
      ← Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype]
  have hg' : IsIso (kernel.ι (P.map var) ≫ cokernel.π (P.map can)) ↔ Function.Bijective g := by
    rw [hg, isIso_comp_left_iff, isIso_comp_right_iff, ConcreteCategory.isIso_iff_bijective]
    rfl
  have hinj (x : LinearMap.ker (P.map var).hom) :
      g x = 0 ↔ (x : P.obj φ) ∈ LinearMap.range (P.map can).hom :=
    Submodule.Quotient.mk_eq_zero _
  rw [hg', Function.Bijective, isCompl_iff, Submodule.disjoint_def,
    Submodule.codisjoint_iff_exists_add_eq]
  refine and_congr ?_ ?_
  · rw [injective_iff_map_eq_zero]
    exact ⟨fun h x hx hx' => congrArg Subtype.val (h ⟨x, hx'⟩ ((hinj _).2 hx)),
      fun h x hx => Subtype.ext (h x ((hinj x).1 hx) x.2)⟩
  · constructor
    · intro h x
      obtain ⟨y, hy⟩ := h ((LinearMap.range (P.map can).hom).mkQ x)
      exact ⟨x - y, y, (Submodule.Quotient.eq _).1 hy.symm, y.2, sub_add_cancel _ _⟩
    · intro h y
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨a, b, ha, hb, rfl⟩ := h x
      refine ⟨⟨b, hb⟩, (Submodule.Quotient.eq _).2 ?_⟩
      change b - (a + b) ∈ _
      rw [sub_add_cancel_right]
      exact Submodule.neg_mem _ ha

/-- The criterion for a decomposition for the diagram given by two linear maps. -/
theorem nonempty_decomposition_diagram_iff {E F : Type w} [AddCommGroup E] [Module k E]
    [AddCommGroup F] [Module k F] {c : E →ₗ[k] F} {v : F →ₗ[k] E} :
    Nonempty ((support (ModuleCat k)).Decomposition
      (diagram (ModuleCat.ofHom c) (ModuleCat.ofHom v))) ↔
        IsCompl (LinearMap.range c) (LinearMap.ker v) := by
  rw [nonempty_decomposition_iff_isCompl, diagram_map_can, diagram_map_var]
  rfl

/-! ### Diagrams of rational vector spaces -/

namespace Example

open ZeroObject

/-- The diagram `ℚ² → ℚ² → ℚ²` with `can (x, y) = (y, 0)` and `var (s, t) = (s, 0)`. The monodromy
`1 + var ∘ can` is not semisimple, see `NearbyVanishing.Example.monodromy_P`. -/
noncomputable def P : Index ⥤ ModuleCat.{0} ℚ :=
  diagram (ModuleCat.ofHom (Matrix.toLin' !![(0 : ℚ), 1; 0, 0]))
    (ModuleCat.ofHom (Matrix.toLin' !![(1 : ℚ), 0; 0, 0]))

/-- The diagram `ℚ² → ℚ → ℚ²` with `can (x, y) = y` and `var s = (s, 0)`. -/
noncomputable def Q : Index ⥤ ModuleCat.{0} ℚ :=
  diagram (ModuleCat.ofHom (LinearMap.proj 1))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![1, 0]))

/-- The diagram `0 → ℚ → 0`. -/
noncomputable def δ : Index ⥤ ModuleCat.{0} ℚ :=
  skyscraper (.of ℚ ℚ)

/-- The diagram `ℚ → ℚ → ℚ` with `can = 1` and `var = 0`. -/
noncomputable def N : Index ⥤ ModuleCat.{0} ℚ :=
  diagram (ModuleCat.ofHom LinearMap.id) (ModuleCat.ofHom (0 : ℚ →ₗ[ℚ] ℚ))

/-- The diagram `ℚ → ℚ → ℚ` with `can = 0` and `var = 1`. -/
noncomputable def N' : Index ⥤ ModuleCat.{0} ℚ :=
  diagram (ModuleCat.ofHom (0 : ℚ →ₗ[ℚ] ℚ)) (ModuleCat.ofHom LinearMap.id)

/-- The matrix of `1 + var ∘ can` for the diagram `P`. -/
theorem monodromy_P : 1 + !![(1 : ℚ), 0; 0, 0] * !![(0 : ℚ), 1; 0, 0] = !![1, 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The diagram `P` is a sum of diagrams with strict support. -/
theorem nonempty_decomposition_P : Nonempty ((support _).Decomposition P) := by
  rw [P, nonempty_decomposition_diagram_iff, isCompl_iff, Submodule.disjoint_def,
    Submodule.codisjoint_iff_exists_add_eq]
  refine ⟨?_, fun x => ⟨![x 0, 0], ![0, x 1], ⟨![0, x 0], ?_⟩, ?_, ?_⟩⟩
  · rintro _ ⟨y, rfl⟩ hy
    have h1 := congrFun (LinearMap.mem_ker.1 hy) 0
    ext i
    fin_cases i <;> simp_all [Matrix.vecHead, Matrix.vecTail]
  · ext i; fin_cases i <;> simp
  · rw [LinearMap.mem_ker]
    ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

/-- The diagram `Q` has the disc as strict support. -/
theorem hasStrictSupport_Q : (support _).HasStrictSupport Q true := by
  rw [Q, hasStrictSupport_diagram_iff, ModuleCat.epi_iff_surjective, ModuleCat.mono_iff_injective]
  refine ⟨fun (s : ℚ) => ⟨![0, s], rfl⟩, fun (s t : ℚ) hst => ?_⟩
  simpa using congrFun hst 0

/-- The diagram `δ` has the origin as strict support. -/
theorem hasStrictSupport_δ : (support _).HasStrictSupport δ false :=
  hasStrictSupport_false_iff.2 (isZero_zero _)

private theorem P_map_can : P.map can = ModuleCat.ofHom (Matrix.toLin' !![(0 : ℚ), 1; 0, 0]) :=
  diagram_map_can _ _

private theorem P_map_var : P.map var = ModuleCat.ofHom (Matrix.toLin' !![(1 : ℚ), 0; 0, 0]) :=
  diagram_map_var _ _

private theorem Q_map_can : Q.map can = ModuleCat.ofHom (LinearMap.proj 1) :=
  diagram_map_can _ _

private theorem Q_map_var :
    Q.map var = ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![1, 0]) :=
  diagram_map_var _ _

/-- The inclusion of the summand `δ` of `P`: the second basis vector is in the kernel of `var`. -/
noncomputable def ιδ : δ ⟶ P :=
  homMk 0 (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![0, 1]))
    ((isZero_zero _).eq_of_src _ _) <| by
      have h : Matrix.toLin' !![(1 : ℚ), 0; 0, 0] ∘ₗ
          LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![0, 1] = 0 := by
        ext i; fin_cases i <;> simp
      rw [P_map_var]
      exact comp_zero.trans (congrArg ModuleCat.ofHom h).symm

/-- The decomposition of the diagram `P` into the summands `Q` and `δ`. -/
noncomputable def decompositionP : (support _).Decomposition P where
  support := Finset.univ
  obj
    | false => δ
    | true => Q
  ι
    | false => ιδ
    | true => homMk (𝟙 _) (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![1, 0]))
        (by
          have h : LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![1, 0] ∘ₗ LinearMap.proj 1 =
              Matrix.toLin' !![(0 : ℚ), 1; 0, 0] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [P_map_can, Q_map_can]
          exact (congrArg ModuleCat.ofHom h).trans (Category.id_comp _).symm)
        (by
          have h : LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![1, 0] =
              Matrix.toLin' !![(1 : ℚ), 0; 0, 0] ∘ₗ
                LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![1, 0] := by
            ext i; fin_cases i <;> simp
          rw [P_map_var, Q_map_var]
          exact (Category.comp_id _).trans (congrArg ModuleCat.ofHom h))
  π
    | false => homMk 0 (ModuleCat.ofHom (LinearMap.proj 1))
        (by
          have h : LinearMap.proj 1 ∘ₗ Matrix.toLin' !![(0 : ℚ), 1; 0, 0] = 0 := by
            ext i; fin_cases i <;> simp
          rw [P_map_can]
          exact (congrArg ModuleCat.ofHom h).trans
            (zero_comp : (0 : P.obj ψ ⟶ δ.obj ψ) ≫ δ.map can = 0).symm)
        ((isZero_zero _).eq_of_tgt _ _)
    | true => homMk (𝟙 _) (ModuleCat.ofHom (LinearMap.proj 0))
        (by
          have h : LinearMap.proj 0 ∘ₗ Matrix.toLin' !![(0 : ℚ), 1; 0, 0] = LinearMap.proj 1 := by
            ext i; fin_cases i <;> simp
          rw [P_map_can, Q_map_can]
          exact (congrArg ModuleCat.ofHom h).trans (Category.id_comp _).symm)
        (by
          have h : Matrix.toLin' !![(1 : ℚ), 0; 0, 0] =
              LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![1, 0] ∘ₗ LinearMap.proj 0 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [P_map_var, Q_map_var]
          exact (Category.comp_id _).trans (congrArg ModuleCat.ofHom h))
  hasStrictSupport
    | false => hasStrictSupport_δ
    | true => hasStrictSupport_Q
  ι_π_self
    | false => by
        have h : LinearMap.proj 1 ∘ₗ LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![0, 1] =
            LinearMap.id := by ext; simp
        exact hom_ext ((isZero_zero _).eq_of_src _ _) (congrArg ModuleCat.ofHom h)
    | true => by
        have h : LinearMap.proj 0 ∘ₗ LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![1, 0] =
            LinearMap.id := by ext; simp
        exact hom_ext (Category.comp_id _) (congrArg ModuleCat.ofHom h)
  total := by
    have h : LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![1, 0] ∘ₗ LinearMap.proj 0 +
        LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) ![0, 1] ∘ₗ LinearMap.proj 1 = LinearMap.id := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [Fintype.sum_bool]
    have h' : 𝟙 (P.obj ψ) ≫ 𝟙 (P.obj ψ) + (0 : P.obj ψ ⟶ δ.obj ψ) ≫ (0 : δ.obj ψ ⟶ P.obj ψ) =
        𝟙 (P.obj ψ) := by rw [Category.comp_id, zero_comp, add_zero]
    exact hom_ext h' (congrArg ModuleCat.ofHom h)

instance : Mono ιδ :=
  inferInstanceAs (Mono (decompositionP.ι false))

/-- The endomorphism ring of `P` is the product of the endomorphism rings of `Q` and `δ`. -/
noncomputable def endP : End P ≃+* End Q × End δ :=
  decompositionP.endEquiv.trans
    { toFun f := (f ⟨true, Finset.mem_univ _⟩, f ⟨false, Finset.mem_univ _⟩)
      invFun g
        | ⟨true, _⟩ => g.1
        | ⟨false, _⟩ => g.2
      left_inv f := by
        funext a
        rcases a with ⟨_ | _, _⟩ <;> rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }

/-- The summand of `P` with the origin as support is the image of the kernel of `var`. -/
theorem imageSubobject_fromKernel_P : imageSubobject (fromKernel P) = Subobject.mk ιδ :=
  decompositionP.imageSubobject_eq_of_minimal (b := false) (fun _ _ h => le_bot_iff.1 h)
    (support_skyscraper _) (isColocal_fromKernel P)

/-- The summand with the origin as support is the same subobject for every decomposition of `P`. -/
theorem mk_ι_eq_mk_ιδ (D : (support _).Decomposition P) :
    Subobject.mk (D.ι false) = Subobject.mk ιδ :=
  D.mk_ι_eq decompositionP false

/-- There are no nonzero morphisms from `δ` to `Q`. -/
theorem eq_zero_of_δ_to_Q (f : δ ⟶ Q) : f = 0 :=
  hasStrictSupport_δ.hom_eq_zero hasStrictSupport_Q Bool.false_ne_true f

private theorem id_ne_zero : 𝟙 (ModuleCat.of ℚ ℚ) ≠ 0 := fun h =>
  (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg (fun f => f.hom (1 : ℚ)) h)

/-- The diagram `N` has no nonzero quotient with the origin as support, but it has the subobject
`δ`. So the condition on subobjects in the definition of strict support is needed for the vanishing
of the morphisms. -/
theorem quotient_N : (∀ Y, (support _).supp false Y → ∀ f : N ⟶ Y, f = 0) ∧
    ∃ f : δ ⟶ N, f ≠ 0 := by
  have h : N.map var = 0 := diagram_map_var _ _
  refine ⟨epi_can_iff.1 ?_, homMk 0 (𝟙 (ModuleCat.of ℚ ℚ)) ((isZero_zero _).eq_of_src _ _) ?_,
    fun h => id_ne_zero (NatTrans.congr_app h φ)⟩
  · rw [N, diagram_map_can]
    exact inferInstanceAs (Epi (𝟙 (ModuleCat.of ℚ ℚ)))
  · rw [h]
    exact comp_zero.trans comp_zero.symm

/-- The diagram `N'` has no nonzero subobject with the origin as support, but it has the quotient
`δ`. So the condition on quotients in the definition of strict support is needed for the vanishing
of the morphisms. -/
theorem subobject_N' : (∀ Y, (support _).supp false Y → ∀ f : Y ⟶ N', f = 0) ∧
    ∃ f : N' ⟶ δ, f ≠ 0 := by
  have h : N'.map can = 0 := diagram_map_can _ _
  refine ⟨mono_var_iff.1 ?_, homMk 0 (𝟙 (ModuleCat.of ℚ ℚ)) ?_ ((isZero_zero _).eq_of_tgt _ _),
    fun h => id_ne_zero (NatTrans.congr_app h φ)⟩
  · rw [N', diagram_map_var]
    exact inferInstanceAs (Mono (𝟙 (ModuleCat.of ℚ ℚ)))
  · rw [h]
    exact zero_comp.trans zero_comp.symm

/-- The diagram `N` has no decomposition by strict support. -/
theorem isEmpty_decomposition_N : IsEmpty ((support _).Decomposition N) := by
  rw [← not_nonempty_iff, N, nonempty_decomposition_diagram_iff]
  intro h
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (Submodule.disjoint_def.1 h.disjoint 1 ⟨1, rfl⟩ rfl)

end Example

end Module

end NearbyVanishing
