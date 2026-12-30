/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.DerivedAdjunction
import Geomlib.Sheaves.ExactOn
import Geomlib.Sheaves.SheafPullback
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Classes on a space and their action on the direct image

Let `f : M ⟶ X` be a continuous map. The derived direct image `F` of a complex `G` on `M` is
described by its universal property. A class `η : G ⟶ G⟦2⟧`, which for the constant sheaf `G` is an
element of the second cohomology group of `M`, acts on `F`. If these classes form a space of
dimension `1`, the theorem of Lefschetz for one class implies it for every class that is not zero.

## Main definitions

* `ModuleSheaf.IsDirectImage f ε`: the complex `F` with `ε : f⁻¹F ⟶ G` is the derived direct image.
* `ModuleSheaf.BijectiveOnPullback f G K`: the inverse image is bijective on the morphisms from `G`
  to the shifts of `K`.
* `ModuleSheaf.IsActionOf ε α η`: the morphism `α : F ⟶ F⟦2⟧` is the action of `η`.

## Main results

* `ModuleSheaf.isDirectImage_counit`: a right adjoint of the inverse image gives direct images.
* `ModuleSheaf.IsDirectImage.existsUnique_iso`: the direct image is unique.
* `ModuleSheaf.IsDirectImage.shift`: the shift of a direct image.
* `ModuleSheaf.IsDirectImage.existsUnique_shiftedHom`: every class on `M` acts on the direct image,
  by exactly one morphism.
* `ModuleSheaf.isLefschetz_of_finrank_eq_one`: the theorem of Lefschetz for one class and for all.
-/

open CategoryTheory Limits Pretriangulated Triangulated

universe w v v' u u'

namespace ModuleSheaf

variable {k : Type u} [Ring k] [∀ Z : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Z)]
  {X Y : TopCat.{u}}

/-! ### Direct images -/

/-- **Direct images**: the complex `F` with the morphism `ε : f⁻¹F ⟶ G` is the derived direct image
of `G` under `f`. This is the universal property; no construction of the derived functor is
needed. -/
def IsDirectImage (f : X ⟶ Y) {G : DerivedCategory (ModuleSheaf k X)}
    {F : DerivedCategory (ModuleSheaf k Y)} (ε : (pullback k f).mapDerivedCategory.obj F ⟶ G) :
    Prop :=
  ∀ K : DerivedCategory (ModuleSheaf k Y), Function.Bijective fun α : K ⟶ F =>
    (pullback k f).mapDerivedCategory.map α ≫ ε

/-- A right adjoint of the inverse image of complexes gives direct images. -/
theorem isDirectImage_counit {f : X ⟶ Y}
    {S : DerivedCategory (ModuleSheaf k X) ⥤ DerivedCategory (ModuleSheaf k Y)}
    (adj : (pullback k f).mapDerivedCategory ⊣ S) (G : DerivedCategory (ModuleSheaf k X)) :
    IsDirectImage f (adj.counit.app G) := fun K => by
  have h : (fun α : K ⟶ S.obj G => (pullback k f).mapDerivedCategory.map α ≫ adj.counit.app G) =
      (adj.homEquiv K G).symm := funext fun α => (adj.homEquiv_counit ..).symm
  exact h ▸ (adj.homEquiv K G).symm.bijective

private theorem bijective_comp_shift_map {A : Type*} [Category* A] [HasShift A ℤ] {K K' : A} {n : ℤ}
    (e : K ≅ K'⟦n⟧) (L : A) : Function.Bijective fun β : K' ⟶ L => e.hom ≫ β⟦n⟧' :=
  e.homFromEquiv.symm.bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor A n)).map_bijective K' L)

namespace IsDirectImage

variable {f : X ⟶ Y} {G : DerivedCategory (ModuleSheaf k X)}
  {F F' : DerivedCategory (ModuleSheaf k Y)} {ε : (pullback k f).mapDerivedCategory.obj F ⟶ G}
  {ε' : (pullback k f).mapDerivedCategory.obj F' ⟶ G}

/-- The direct image is unique up to a unique isomorphism. -/
theorem existsUnique_iso (h : IsDirectImage f ε) (h' : IsDirectImage f ε') :
    ∃! e : F ≅ F', (pullback k f).mapDerivedCategory.map e.hom ≫ ε' = ε := by
  let P := (pullback k f).mapDerivedCategory
  obtain ⟨u, hu⟩ := (h' F).surjective ε
  obtain ⟨v, hv⟩ := (h F').surjective ε'
  replace hu : P.map u ≫ ε' = ε := hu
  replace hv : P.map v ≫ ε = ε' := hv
  have h1 : u ≫ v = 𝟙 F := (h F).injective <| by
    change P.map (u ≫ v) ≫ ε = P.map (𝟙 F) ≫ ε
    rw [P.map_comp, Category.assoc, hv, hu, P.map_id, Category.id_comp]
  have h2 : v ≫ u = 𝟙 F' := (h' F').injective <| by
    change P.map (v ≫ u) ≫ ε' = P.map (𝟙 F') ≫ ε'
    rw [P.map_comp, Category.assoc, hu, hv, P.map_id, Category.id_comp]
  exact ⟨⟨u, v, h1, h2⟩, hu, fun e he => Iso.ext ((h' F).injective (he.trans hu.symm))⟩

/-- The shift of a direct image is the direct image of the shift. -/
theorem shift (h : IsDirectImage f ε) (n : ℤ) : IsDirectImage f
    (((pullback k f).mapDerivedCategory.commShiftIso n).hom.app F ≫ ε⟦n⟧') := fun K => by
  let P := (pullback k f).mapDerivedCategory
  let K' := K⟦-n⟧
  let e : K ≅ K'⟦n⟧ := (shiftNegShift K n).symm
  have h1 : (fun α : K ⟶ F⟦n⟧ => P.map α ≫ (P.commShiftIso n).hom.app F ≫ ε⟦n⟧') ∘
      (fun β : K' ⟶ F => e.hom ≫ β⟦n⟧') =
      (fun γ : P.obj K' ⟶ G => P.map e.hom ≫ (P.commShiftIso n).hom.app K' ≫ γ⟦n⟧') ∘
        fun β => P.map β ≫ ε := by
    funext β
    simp only [Function.comp_apply, P.map_comp, Functor.map_comp, Category.assoc]
    exact congrArg (P.map e.hom ≫ ·) (P.commShiftIso_hom_naturality_assoc β n (ε⟦n⟧'))
  have h2 := (bijective_comp_shift_map (P.mapIso e ≪≫ (P.commShiftIso n).app K') G).comp (h K')
  have h3 : (fun γ : P.obj K' ⟶ G => P.map e.hom ≫ (P.commShiftIso n).hom.app K' ≫ γ⟦n⟧') =
      fun γ => (P.mapIso e ≪≫ (P.commShiftIso n).app K').hom ≫ γ⟦n⟧' :=
    funext fun γ => (Category.assoc _ _ _).symm
  refine (Function.Bijective.of_comp_iff _ (bijective_comp_shift_map e F)).1 ?_
  rw [h1, h3]
  exact h2

/-- **The action of classes on the direct image.** A class `η : G ⟶ G⟦n⟧` on `X` gives exactly one
morphism `F ⟶ F⟦n⟧` that is compatible with `ε`. For the constant sheaf `G` and `n = 2` this is the
cup product with a class of degree `2`. -/
theorem existsUnique_shiftedHom (h : IsDirectImage f ε) {n : ℤ} (η : ShiftedHom G G n) :
    ∃! α : ShiftedHom F F n,
      α.map (pullback k f).mapDerivedCategory ≫ (shiftFunctor _ n).map ε = ε ≫ η := by
  obtain ⟨α, hα, hα'⟩ := (Function.bijective_iff_existsUnique _).1 (h.shift n F) (ε ≫ η)
  refine ⟨α, (Category.assoc _ _ _).trans hα, fun β hβ => hα' β ?_⟩
  exact (Category.assoc _ _ _).symm.trans hβ

end IsDirectImage

/-- **The inverse image under `f` is bijective on the morphisms** from `G` to `K`, in all
degrees. -/
def BijectiveOnPullback (f : X ⟶ Y) (G K : DerivedCategory (ModuleSheaf k Y)) : Prop :=
  ∀ n : ℤ, Function.Bijective fun α : ShiftedHom G K n =>
    α.map (pullback k f).mapDerivedCategory

namespace BijectiveOnPullback

variable {f : X ⟶ Y} {G G' K K' : DerivedCategory (ModuleSheaf k Y)}

/-- The condition depends only on the isomorphism classes of the two complexes. -/
theorem of_iso (h : BijectiveOnPullback f G K) (e : G ≅ G') (e' : K ≅ K') :
    BijectiveOnPullback f G' K' := fun n => by
  let P := (pullback k f).mapDerivedCategory
  let u := Iso.homCongr e ((shiftFunctor _ n).mapIso e')
  let u' := Iso.homCongr (P.mapIso e) ((shiftFunctor _ n).mapIso (P.mapIso e'))
  have h1 : (fun α : ShiftedHom G' K' n => α.map P) ∘ u =
      u' ∘ fun α : ShiftedHom G K n => α.map P := funext fun α => by
    simp only [u, u', Function.comp_apply, Iso.homCongr_apply, ShiftedHom.map, P.map_comp,
      Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
    congr 2
    exact P.commShiftIso_hom_naturality e'.hom n
  exact (Function.Bijective.of_comp_iff _ u.bijective).1 (h1 ▸ u'.bijective.comp (h n))

/-- If `K` is the direct image of its inverse image, then the inverse image is bijective on the
morphisms from every `G` to `K`. -/
theorem of_isDirectImage (h : IsDirectImage f (𝟙 ((pullback k f).mapDerivedCategory.obj K)))
    (G : DerivedCategory (ModuleSheaf k Y)) : BijectiveOnPullback f G K := fun n => by
  convert h.shift n G using 1
  ext α
  simp [ShiftedHom.map]

end BijectiveOnPullback

/-! ### The action of classes -/

section DirectImage

variable {X M : TopCat.{u}} {k : Type u} [Field k]
  [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]
  {C : Type u'} [Category.{v'} C] [HasShift C ℤ]
  {R : C ⥤ DerivedCategory (ModuleSheaf k X)} [R.CommShift ℤ] [R.Full] [R.Faithful]
  {f : M ⟶ X} {F : C} {G : DerivedCategory (ModuleSheaf k M)}

/-- The morphism `α : F ⟶ F⟦2⟧` is the action of the class `η : G ⟶ G⟦2⟧` on the direct
image. -/
def IsActionOf (ε : (pullback k f).mapDerivedCategory.obj (R.obj F) ⟶ G)
    (α : ShiftedHom F F (2 : ℤ)) (η : ShiftedHom G G (2 : ℤ)) : Prop :=
  (α.map R).map (pullback k f).mapDerivedCategory ≫
    (shiftFunctor (DerivedCategory (ModuleSheaf k M)) (2 : ℤ)).map ε = ε ≫ η

variable {ε : (pullback k f).mapDerivedCategory.obj (R.obj F) ⟶ G}

/-- Every class acts on the direct image, by exactly one morphism. -/
theorem existsUnique_isActionOf (hε : IsDirectImage f ε) (η : ShiftedHom G G (2 : ℤ)) :
    ∃! α : ShiftedHom F F (2 : ℤ), IsActionOf ε α η := by
  have h1 : Function.Bijective fun α : ShiftedHom F F (2 : ℤ) => α.map R :=
    ((R.commShiftIso (2 : ℤ)).app F).homToEquiv.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful R).map_bijective F (F⟦(2 : ℤ)⟧))
  obtain ⟨β, hβ, hβ'⟩ := hε.existsUnique_shiftedHom η
  obtain ⟨α, rfl⟩ := h1.surjective β
  exact ⟨α, hβ, fun α' hα' => h1.injective (hβ' _ hα')⟩

/-- **If the space of the classes of degree `2` on `M` has dimension `1`, then the theorem of
Lefschetz for one class implies it for every class that is not zero.** -/
theorem isLefschetz_of_finrank_eq_one [Preadditive C] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [R.IsTriangulated]
    {t : TStructure C} {c : ℤ} (hε : IsDirectImage f ε)
    (hG : Module.finrank k (ShiftedHom G G (2 : ℤ)) = 1)
    {α β : ShiftedHom F F (2 : ℤ)} {η θ : ShiftedHom G G (2 : ℤ)} (hα : IsActionOf ε α η)
    (hβ : IsActionOf ε β θ) (hθ : θ ≠ 0) (h : t.IsLefschetz α c) : t.IsLefschetz β c := by
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hG hθ η
  obtain rfl | ha := eq_or_ne a 0
  · -- the action of the class `0` is zero, so `H^{c - j}(F) = 0` for `j > 0`
    have h1 : α = 0 := (existsUnique_isActionOf hε _).unique hα (by
      simp [IsActionOf, ShiftedHom.map])
    subst h1
    rintro (_ | j)
    · exact h 0
    · have h2 := h (j + 1)
      rw [ShiftedHom.pow, ShiftedHom.comp_zero, Functor.map_zero] at h2
      obtain ⟨h3, h4⟩ := isIsoZeroEquiv _ _ h2
      exact ((IsZero.iff_id_eq_zero _).2 h3).isIso ((IsZero.iff_id_eq_zero _).2 h4) _
  · -- the actions differ by the automorphism `a` of `F`
    let μ' : R.obj F ≅ R.obj F := ⟨a • 𝟙 _, a⁻¹ • 𝟙 _, by simp [smul_smul, ha],
      by simp [smul_smul, ha]⟩
    let μ := R.preimageIso μ'
    have hμ : R.map μ.hom = a • 𝟙 _ := R.map_preimage _
    have h1 : R.map (μ.hom ≫ β) = a • R.map β := by simp [hμ]
    have h2 : R.map (β ≫ μ.hom⟦(2 : ℤ)⟧') = a • R.map β := by
      rw [← cancel_mono ((R.commShiftIso (2 : ℤ)).hom.app F), R.map_comp, Category.assoc,
        R.commShiftIso_hom_naturality, hμ, Functor.map_smul]
      simp
    have h3 : IsActionOf ε (μ.hom ≫ β : F ⟶ F⟦(2 : ℤ)⟧) (a • θ) := by
      have h4 : ShiftedHom.map (μ.hom ≫ β : F ⟶ F⟦(2 : ℤ)⟧) R = a • β.map R := by
        simp only [ShiftedHom.map, h1, Linear.smul_comp]
      rw [IsActionOf, h4, ShiftedHom.map_smul, Linear.smul_comp, Linear.comp_smul]
      exact congrArg (a • ·) hβ
    rw [(existsUnique_isActionOf hε _).unique hα h3] at h
    exact (t.isLefschetz_comp_iff (R.map_injective (h1.trans h2.symm))).1 h

end DirectImage

end ModuleSheaf
