/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.Deligne
import Geomlib.Sheaves.Heart
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# The cohomology in the heart, and the hypothesis of Deligne's theorem

Let `C` be a triangulated category with a t-structure `t` and a heart `H`. In
`Geomlib.Sheaves.Splitting` the cohomology object `H^n(X)` is an object of `C` in degree `n`. Here
we define the functors `H^n : C ⥤ H`, and we show that the hypothesis of Deligne's theorem on a
morphism `η : X ⟶ X⟦2⟧`, see `CategoryTheory.Triangulated.TStructure.IsLefschetz`, is the usual one:
the maps `H^{c - k}(X) ⟶ H^{c + k}(X)` given by `η ^ k` are isomorphisms for all `k ≥ 0`. For the
derived category of an abelian category `A` the maps are those between the homology objects in `A`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.heartCoh H`: the functor `H^0 : C ⥤ H`. The functor `H^n`
  is `(t.heartCoh H).shift n`, that is `X ↦ H^0(X⟦n⟧)`, in the language of
  `Mathlib.CategoryTheory.Shift.ShiftSequence`; the map `H^a(X) ⟶ H^{a + n}(Y)` given by a morphism
  `f : X ⟶ Y⟦n⟧` is `(t.heartCoh H).shiftMap f`.
* `CategoryTheory.Triangulated.TStructure.shiftCompCohIso`: `H^0(X⟦n⟧)` is `H^n(X)⟦n⟧`.
* `CategoryTheory.Triangulated.TStructure.ιHeartCompHeartCohIso`: `H^0` is the identity on the
  heart.
* `DerivedCategory.shiftHeartCohIso`: for the derived category of `A` the functors `H^n` with values
  in the heart `A` are the homology functors. The isomorphisms are compatible with the maps
  `H^a(X) ⟶ H^{a + n}(Y)`, see `DerivedCategory.shiftHeartCohIso_shiftMap`.

## Main results

* The functor `H^0 : C ⥤ H` is homological. This is an instance, and with it Mathlib gives the long
  exact sequence `H^n(X) ⟶ H^n(Y) ⟶ H^n(Z) ⟶ H^{n + 1}(X)` of a distinguished triangle, see
  `CategoryTheory.Functor.homologySequence_exact₂`.
* `CategoryTheory.Triangulated.TStructure.isLefschetz_iff_isIso_shiftMap`: the hypothesis of
  Deligne's theorem in terms of the functors `H^n : C ⥤ H`.
* `DerivedCategory.isIso_coh_map_iff`: a morphism of the derived category is an isomorphism on the
  cohomology object `H^n` of the t-structure if and only if it is one on the homology in degree `n`.
* `DerivedCategory.isLefschetz_iff_isIso_shiftMap`: the hypothesis of Deligne's theorem in terms of
  the homology objects.
-/

open CategoryTheory Limits Pretriangulated Triangulated

universe w v v' u u'

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] (t : TStructure C)

/-! ### The shift and the cohomology objects -/

/-- The objects `H^0(X⟦n⟧)` and `H^n(X)⟦n⟧` are isomorphic, naturally in `X`. -/
noncomputable def shiftCompCohIso (n : ℤ) :
    shiftFunctor C n ⋙ t.coh 0 ≅ t.coh n ⋙ shiftFunctor C n := by
  let F := shiftFunctor C n ⋙ t.coh 0
  let G := t.coh n ⋙ shiftFunctor C n
  -- `H^0(X⟦n⟧) ≅ H^0((τ_{≤ n} X)⟦n⟧) ≅ H^0(H^n(X)⟦n⟧) ≅ τ_{≤ 0} (H^n(X)⟦n⟧) ≅ H^n(X)⟦n⟧`
  have h1 : IsIso (Functor.whiskerRight (t.truncLEι n) F) := (NatTrans.isIso_iff_isIso_app _).2
    fun X => (t.isIso_coh_map_shift_iff (zero_add n) _).2 (t.isIso_coh_map_truncLEι le_rfl X)
  have h2 : IsIso (Functor.whiskerRight (t.cohπ n) F) := (NatTrans.isIso_iff_isIso_app _).2
    fun X => (t.isIso_coh_map_shift_iff (zero_add n) _).2 inferInstance
  have hLE (X : C) : t.IsLE (G.obj X) 0 := t.isLE_shift ((t.coh n).obj X) n n 0 (add_zero n)
  have hGE (X : C) : t.IsGE (G.obj X) 0 := t.isGE_shift ((t.coh n).obj X) n n 0 (add_zero n)
  have h3 : IsIso (Functor.whiskerLeft G (t.cohπ 0)) := (NatTrans.isIso_iff_isIso_app _).2
    fun X => inferInstanceAs (IsIso ((t.cohπ 0).app (G.obj X)))
  have h4 : IsIso (Functor.whiskerLeft G (t.truncLEι 0)) := (NatTrans.isIso_iff_isIso_app _).2
    fun X => inferInstanceAs (IsIso ((t.truncLEι 0).app (G.obj X)))
  exact F.leftUnitor.symm ≪≫ (asIso (Functor.whiskerRight (t.truncLEι n) F)).symm ≪≫
    asIso (Functor.whiskerRight (t.cohπ n) F) ≪≫ (Functor.associator _ _ _).symm ≪≫
    (asIso (Functor.whiskerLeft G (t.cohπ 0))).symm ≪≫
    asIso (Functor.whiskerLeft G (t.truncLEι 0)) ≪≫ G.rightUnitor

/-- Let `F` be a functor that has the same isomorphisms as `H^0`. Then the functor `F.shift n`, that
is `X ↦ F (X⟦n⟧)`, has the same isomorphisms as `H^n`. -/
theorem isIso_shift_map_iff {A : Type*} [Category* A] (F : C ⥤ A) [F.ShiftSequence ℤ]
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (F.map f) ↔ IsIso ((t.coh 0).map f)) (n : ℤ) {X Y : C}
    (f : X ⟶ Y) : IsIso ((F.shift n).map f) ↔ IsIso ((t.coh n).map f) := by
  rw [← t.isIso_coh_map_shift_iff (zero_add n) f, ← hF]
  exact (NatIso.isIso_map_iff (F.isoShift n) f).symm

variable {t} in
/-- Let `F` be a functor that has the same isomorphisms as `H^0`. Then the hypothesis of Deligne's
theorem says that `η ^ k` gives isomorphisms from `F (X⟦c - k⟧)` to `F (X⟦c + k⟧)`. -/
theorem isLefschetz_iff_of_functor {A : Type*} [Category* A] (F : C ⥤ A) [F.ShiftSequence ℤ]
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (F.map f) ↔ IsIso ((t.coh 0).map f)) {X : C}
    (η : ShiftedHom X X (2 : ℤ)) (c : ℤ) : t.IsLefschetz η c ↔
      ∀ k : ℕ, IsIso (F.shiftMap (η.pow k) (c - k) (c + k) (by ring)) := by
  refine forall_congr' fun k => ?_
  rw [Functor.shiftMap, isIso_comp_right_iff]
  exact (t.isIso_shift_map_iff F hF _ _).symm

/-! ### The functors with values in a heart -/

section Heart

variable (H : Type u') [Category.{v'} H] [Preadditive H] [t.Heart H]

/-- The functor `H^0 : C ⥤ H`, where `H` is a heart of the t-structure. -/
noncomputable def heartCoh : C ⥤ H :=
  t.heart.lift (t.coh 0) (fun _ => (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩) ⋙
    (t.heart.lift (t.ιHeart (H := H)) t.ιHeart_obj_mem).inv

/-- As an object of `C`, `H^0(X)` is the cohomology object `τ_{≥ 0} τ_{≤ 0} X`. -/
noncomputable def heartCohCompιHeart : t.heartCoh H ⋙ t.ιHeart ≅ t.coh 0 :=
  Functor.isoWhiskerLeft
    (t.heart.lift (t.coh 0) (fun _ => (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩))
    (Functor.isoWhiskerRight
      (t.heart.lift (t.ιHeart (H := H)) t.ιHeart_obj_mem).asEquivalence.counitIso t.heart.ι)

/-- The functors `H^n : C ⥤ H`, given by `X ↦ H^0(X⟦n⟧)`. -/
noncomputable instance : (t.heartCoh H).ShiftSequence ℤ := .tautological _ _

/-- As an object of `C`, `H^n(X)` is the cohomology object `τ_{≥ n} τ_{≤ n} X`, shifted to
degree `0`. -/
noncomputable def shiftHeartCohCompιHeart (n : ℤ) :
    (t.heartCoh H).shift n ⋙ t.ιHeart ≅ t.coh n ⋙ shiftFunctor C n :=
  Functor.isoWhiskerLeft (shiftFunctor C n) (t.heartCohCompιHeart H) ≪≫ t.shiftCompCohIso n

theorem isIso_heartCoh_map_iff {X Y : C} (f : X ⟶ Y) :
    IsIso ((t.heartCoh H).map f) ↔ IsIso ((t.coh 0).map f) := by
  rw [← NatIso.isIso_map_iff (t.heartCohCompιHeart H) f]
  exact ⟨fun _ => inferInstanceAs (IsIso (t.ιHeart.map ((t.heartCoh H).map f))),
    fun h => have : IsIso (t.ιHeart.map ((t.heartCoh H).map f)) := h
      isIso_of_reflects_iso _ (t.ιHeart (H := H))⟩

variable {t} in
/-- **The hypothesis of Deligne's theorem is the conclusion of the relative hard Lefschetz
theorem**: for every `k ≥ 0` the map `H^{c - k}(X) ⟶ H^{c + k}(X)` given by `η ^ k` is an
isomorphism of the heart. -/
theorem isLefschetz_iff_isIso_shiftMap {X : C} (η : ShiftedHom X X (2 : ℤ)) (c : ℤ) :
    t.IsLefschetz η c ↔
      ∀ k : ℕ, IsIso ((t.heartCoh H).shiftMap (η.pow k) (c - k) (c + k) (by ring)) :=
  isLefschetz_iff_of_functor _ (fun _ _ => t.isIso_heartCoh_map_iff H) η c

end Heart

/-! ### Objects of the heart -/

section Object

variable {H : Type u'} [Category.{v'} H] [Preadditive H] [t.Heart H]

variable (H) in
/-- On the heart, `H^0` is the identity. -/
noncomputable def ιHeartCompHeartCohIso : t.ιHeart ⋙ t.heartCoh H ≅ 𝟭 H := by
  let i : H ⥤ C := t.ιHeart
  have hLE (X : H) : t.IsLE (i.obj X) 0 := inferInstanceAs (t.IsLE (t.ιHeart.obj X) 0)
  have hGE (X : H) : t.IsGE (i.obj X) 0 := inferInstanceAs (t.IsGE (t.ιHeart.obj X) 0)
  have h1 : IsIso (Functor.whiskerLeft i (t.cohπ 0)) := (NatTrans.isIso_iff_isIso_app _).2
    fun X => inferInstanceAs (IsIso ((t.cohπ 0).app (i.obj X)))
  have h2 : IsIso (Functor.whiskerLeft i (t.truncLEι 0)) := (NatTrans.isIso_iff_isIso_app _).2
    fun X => inferInstanceAs (IsIso ((t.truncLEι 0).app (i.obj X)))
  exact Functor.fullyFaithfulCancelRight i (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft i (t.heartCohCompιHeart H) ≪≫
    (asIso (Functor.whiskerLeft i (t.cohπ 0))).symm ≪≫
    asIso (Functor.whiskerLeft i (t.truncLEι 0)) ≪≫ i.rightUnitor ≪≫ i.leftUnitor.symm)

/-- For `n ≠ 0` the functor `H^n` is zero on the heart. -/
theorem isZero_shift_heartCoh_obj_ιHeart_obj {n : ℤ} (hn : n ≠ 0) (X : H) :
    IsZero (((t.heartCoh H).shift n).obj (t.ιHeart.obj X)) := by
  have h : IsZero ((t.coh n).obj (t.ιHeart.obj X)) := by
    obtain hn | hn := lt_or_gt_of_ne hn
    · exact t.isZero_coh_of_isGE hn _
    · exact t.isZero_coh_of_isLE hn _
  have h' : IsZero (t.ιHeart.obj (((t.heartCoh H).shift n).obj (t.ιHeart.obj X))) :=
    ((shiftFunctor C n).map_isZero h).of_iso ((t.shiftHeartCohCompιHeart H n).app _)
  refine (IsZero.iff_id_eq_zero _).2 (t.ιHeart.map_injective ?_)
  rw [t.ιHeart.map_zero]
  exact h'.eq_of_src _ _

end Object

/-! ### The long exact sequence -/

section Homological

variable (H : Type u') [Category.{v'} H]

instance [Preadditive H] [t.Heart H] : (t.heartCoh H).PreservesZeroMorphisms where
  map_zero X Y := (t.ιHeart (H := H)).map_injective <| by
    have h := (t.heartCohCompιHeart H).hom.naturality (0 : X ⟶ Y)
    rw [(t.coh 0).map_zero, comp_zero] at h
    rw [t.ιHeart.map_zero, ← cancel_mono ((t.heartCohCompιHeart H).hom.app Y), zero_comp]
    exact h

/-- **The functor `H^0` with values in a heart is homological**: it maps distinguished triangles to
exact sequences. The long exact sequence of the functors `H^n` is given by the lemmas
`homologySequence_exact₁`, `homologySequence_exact₂` and `homologySequence_exact₃` of the namespace
`CategoryTheory.Functor`. -/
instance [Abelian H] [t.Heart H] : (t.heartCoh H).IsHomological where
  exact T hT := by
    let e := t.heartCohCompιHeart H
    let i : H ⥤ C := t.ιHeart
    have hi (B : H) : t.IsGE (i.obj B) 0 := inferInstanceAs (t.IsGE (t.ιHeart.obj B) 0)
    have hi' (B : H) : t.IsLE (i.obj B) 0 := inferInstanceAs (t.IsLE (t.ιHeart.obj B) 0)
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A (x₂ : A ⟶ (t.heartCoh H).obj T.obj₂) (hx₂ : x₂ ≫ (t.heartCoh H).map T.mor₂ = 0)
    -- the fibre product `P` of `A` and `τ_{≤ 0} Y` over `H^0(Y)`
    let T₁ := (t.triangleLEGE (-1) 0 rfl).obj ((t.truncLE 0).obj T.obj₂)
    have hT₁ : T₁ ∈ distTriang C := t.triangleLEGE_distinguished (-1) 0 rfl _
    have hW₁ : t.IsLE (T₁.obj₁⟦(1 : ℤ)⟧) (-1) := by
      have : t.IsLE T₁.obj₁ (-1) := inferInstanceAs (t.IsLE ((t.truncLE (-1)).obj _) (-1))
      have := t.isLE_shift T₁.obj₁ (-1) 1 (-2)
      exact t.isLE_of_le _ (-2) (-1)
    let φ : i.obj A ⟶ (t.coh 0).obj T.obj₂ := i.map x₂ ≫ e.hom.app T.obj₂
    obtain ⟨P, q, h, hP⟩ := distinguished_cocone_triangle₁ (φ ≫ T₁.mor₃)
    have hP0 : t.IsLE P 0 := by
      refine t.isLE₂ _ (inv_rot_of_distTriang _ hP) 0 ?_ (hi' A)
      exact t.isLE_shift (T₁.obj₁⟦(1 : ℤ)⟧) (-1) (-1) 0
    obtain ⟨p, hp⟩ : ∃ p : P ⟶ (t.truncLE 0).obj T.obj₂, q ≫ φ = p ≫ (t.cohπ 0).app T.obj₂ :=
      Triangle.coyoneda_exact₃ _ hT₁ (q ≫ φ) (by
        rw [Category.assoc]
        exact comp_distTriang_mor_zero₁₂ _ hP)
    -- the fibre `P'` of `P ⟶ τ_{≤ -1} Z`
    obtain ⟨w, hw⟩ := t.exists_eq_comp_of_comp_cohπ_eq_zero (m := -1) (n := 0) rfl
      (p ≫ (t.truncLE 0).map T.mor₂) (by
        rw [Category.assoc, (t.cohπ 0).naturality, ← Category.assoc, ← hp, Category.assoc,
          Category.assoc, ← e.hom.naturality]
        change q ≫ i.map x₂ ≫ i.map ((t.heartCoh H).map T.mor₂) ≫ _ = 0
        rw [← i.map_comp_assoc, hx₂, i.map_zero, zero_comp, comp_zero])
    obtain ⟨P', u, h', hP'⟩ := distinguished_cocone_triangle₁ w
    have hP'0 : t.IsLE P' 0 := by
      refine t.isLE₂ _ (inv_rot_of_distTriang _ hP') 0 ?_ hP0
      exact t.isLE_shift ((t.truncLE (-1)).obj T.obj₃) (-1) (-1) 0
    have huw : u ≫ w = 0 := comp_distTriang_mor_zero₁₂ _ hP'
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hT (u ≫ p ≫ (t.truncLEι 0).app T.obj₂) (by
      have := (t.truncLEι 0).naturality T.mor₂
      dsimp only [Functor.id_map] at this
      rw [Category.assoc, Category.assoc, ← this, ← Category.assoc p, hw, reassoc_of% huw,
        zero_comp])
    -- the morphism `H^0(P') ⟶ A`
    let s : (t.coh 0).obj P' ⟶ i.obj A := t.descTruncGE ((t.truncLEι 0).app P' ≫ u ≫ q) 0
    have hs : (t.cohπ 0).app P' ≫ s = (t.truncLEι 0).app P' ≫ u ≫ q := t.π_descTruncGE _ 0
    let π : (t.heartCoh H).obj P' ⟶ A := i.preimage (e.hom.app P' ≫ s)
    have hπ : e.inv.app P' ≫ i.map π = s := by
      rw [i.map_preimage, e.inv_hom_id_app_assoc]
    refine ⟨(t.heartCoh H).obj P', π, ?_, (t.heartCoh H).map x, ?_⟩
    · refine (Preadditive.epi_iff_cancel_zero _).2 fun B b hb => i.map_injective ?_
      have h1 : (t.truncLEι 0).app P' ≫ u ≫ q ≫ i.map b = 0 := by
        have : (t.cohπ 0).app P' ≫ e.inv.app P' ≫ i.map (π ≫ b) =
          (t.cohπ 0).app P' ≫ e.inv.app P' ≫ i.map 0 := by rw [hb]
        rwa [i.map_comp, reassoc_of% hπ, reassoc_of% hs, i.map_zero, comp_zero, comp_zero] at this
      have h2 : u ≫ q ≫ i.map b = 0 :=
        (cancel_epi ((t.truncLEι 0).app P')).1 (h1.trans comp_zero.symm)
      obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hP' (q ≫ i.map b) h2
      have h3 : q ≫ i.map b = 0 := by
        have : t.IsLE ((t.truncLE (-1)).obj T.obj₃) (-1) := inferInstance
        rw [hk, t.zero_of_isLE_of_isGE k (-1) 0 (by lia) this inferInstance, comp_zero]
      obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hP (i.map b) h3
      rw [hk, t.zero_of_isLE_of_isGE k (-1) 0 (by lia) hW₁ inferInstance, comp_zero, i.map_zero]
    · change π ≫ x₂ = (t.heartCoh H).map x ≫ (t.heartCoh H).map T.mor₁
      rw [← Functor.map_comp, ← hx]
      refine i.map_injective ?_
      rw [← cancel_epi (e.inv.app P'), ← cancel_mono (e.hom.app T.obj₂), i.map_comp,
        reassoc_of% hπ]
      let f : P' ⟶ T.obj₂ := u ≫ p ≫ (t.truncLEι 0).app T.obj₂
      have h1 : (t.truncLE 0).map f = (t.truncLEι 0).app P' ≫ u ≫ p :=
        t.to_truncLE_obj_ext (((t.truncLEι 0).naturality f).trans (by simp [f]))
      have h2 : (e.inv.app P' ≫ i.map ((t.heartCoh H).map f)) ≫ e.hom.app T.obj₂ =
          (t.coh 0).map f := (Category.assoc _ _ _).trans (NatIso.naturality_1 e f)
      refine t.from_truncGE_obj_ext (n := 0) ?_
      change (t.cohπ 0).app P' ≫ (s ≫ i.map x₂) ≫ e.hom.app T.obj₂ =
        (t.cohπ 0).app P' ≫ (e.inv.app P' ≫ i.map ((t.heartCoh H).map f)) ≫ e.hom.app T.obj₂
      rw [h2, ← (t.cohπ 0).naturality, h1, Category.assoc, reassoc_of% hs, Category.assoc,
        Category.assoc, ← hp]

end Homological

end CategoryTheory.Triangulated.TStructure

/-- The isomorphisms `F (X⟦n⟧) ≅ (F.shift n) X` are compatible with the shifts. -/
theorem CategoryTheory.Functor.map_shiftFunctorAdd'_inv_comp_isoShift {C A M : Type*}
    [Category* C] [Category* A] [AddMonoid M] [HasShift C M] (F : C ⥤ A) [F.ShiftSequence M]
    (n a a' : M) (h : n + a = a') (X : C) :
    F.map ((shiftFunctorAdd' C n a a' h).inv.app X) ≫ (F.isoShift a').hom.app X =
      (F.isoShift a).hom.app (X⟦n⟧) ≫ (F.shiftIso n a a' h).hom.app X := by
  have h1 := F.shiftIso_hom_app_comp a n a' h 0 a a' (add_zero a) h X
  have h2 := (F.isoShiftZero M).inv.naturality ((shiftFunctorAdd' C n a a' h).inv.app X)
  dsimp only [Functor.isoShift, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom]
  rw [Category.assoc, h1, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h2

/-! ### The derived category -/

namespace DerivedCategory

open HomologySequence TStructure

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

private theorem isIso_homologyMap_truncLEι (n : ℤ) (X : DerivedCategory A) :
    IsIso ((homologyFunctor A n).map ((t.truncLEι n).app X)) := by
  have hT := t.triangleLEGE_distinguished n (n + 1) rfl X
  have h0 (i : ℤ) (hi : i < n + 1) :
      IsZero ((homologyFunctor A i).obj ((t.truncGE (n + 1)).obj X)) :=
    isZero_of_isGE _ (n + 1) i hi
  have h1 := (epi_homologyMap_mor₁_iff _ hT n).2 ((h0 n (by lia)).eq_of_tgt _ _)
  have h2 := (mono_homologyMap_mor₁_iff _ hT (n - 1) n).2 ((h0 (n - 1) (by lia)).eq_of_src _ _)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ h2 h1

private theorem isIso_homologyMap_truncGEπ (n : ℤ) (X : DerivedCategory A) :
    IsIso ((homologyFunctor A n).map ((t.truncGEπ n).app X)) := by
  have hT := t.triangleLEGE_distinguished (n - 1) n (by lia) X
  have h0 (i : ℤ) (hi : n - 1 < i) :
      IsZero ((homologyFunctor A i).obj ((t.truncLE (n - 1)).obj X)) :=
    isZero_of_isLE _ (n - 1) i hi
  have h1 := (epi_homologyMap_mor₂_iff _ hT n (n + 1)).2 ((h0 (n + 1) (by lia)).eq_of_tgt _ _)
  have h2 := (mono_homologyMap_mor₂_iff _ hT n).2 ((h0 n (by lia)).eq_of_src _ _)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ h2 h1

/-- The homology in degree `n` of the cohomology object `H^n(X)` of the canonical t-structure is the
homology of `X`. -/
noncomputable def cohCompHomologyFunctorIso (n : ℤ) :
    (t (C := A)).coh n ⋙ homologyFunctor A n ≅ homologyFunctor A n := by
  let F := homologyFunctor A n
  -- the homology in degree `n` of `X`, `τ_{≤ n} X` and `τ_{≥ n} τ_{≤ n} X`
  have h1 : IsIso (Functor.whiskerRight (t.truncLEι n) F) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun X => isIso_homologyMap_truncLEι n X
  have h2 : IsIso (Functor.whiskerRight (t.cohπ n) F) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun X => isIso_homologyMap_truncGEπ n ((t.truncLE n).obj X)
  exact (asIso (Functor.whiskerRight (t.cohπ n) F)).symm ≪≫
    asIso (Functor.whiskerRight (t.truncLEι n) F) ≪≫ F.leftUnitor

/-- A morphism of the derived category is an isomorphism on the cohomology object `H^n` of the
canonical t-structure if and only if it is an isomorphism on the homology in degree `n`. -/
theorem isIso_coh_map_iff {n : ℤ} {X Y : DerivedCategory A} (f : X ⟶ Y) :
    IsIso ((t.coh n).map f) ↔ IsIso ((homologyFunctor A n).map f) := by
  refine Iff.trans ?_ (NatIso.isIso_map_iff (cohCompHomologyFunctorIso n) f)
  refine ⟨fun h => (homologyFunctor A n).map_isIso _,
    fun h => (DerivedCategory.isIso_iff A _).2 fun i => ?_⟩
  obtain rfl | hi := eq_or_ne i n
  · exact h
  have h0 (X : DerivedCategory A) : IsZero ((homologyFunctor A i).obj ((t.coh n).obj X)) := by
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact isZero_of_isGE _ n i hi
    · exact isZero_of_isLE _ n i hi
  exact isIso_of_source_target_iso_zero _ (h0 X).isoZero (h0 Y).isoZero

/-- **The hypothesis of Deligne's theorem in the derived category**: for every `k ≥ 0` the map
`H^{c - k}(X) ⟶ H^{c + k}(X)` between the homology objects that is given by `η ^ k` is an
isomorphism. -/
theorem isLefschetz_iff_isIso_shiftMap {X : DerivedCategory A} (η : ShiftedHom X X (2 : ℤ))
    (c : ℤ) : t.IsLefschetz η c ↔
      ∀ k : ℕ, IsIso ((homologyFunctor A 0).shiftMap (η.pow k) (c - k) (c + k) (by ring)) :=
  isLefschetz_iff_of_functor _ (fun _ _ f => (isIso_coh_map_iff f).symm) η c

variable (A) in
/-- The functor `H^0` with values in the heart `A` of the derived category is the homology in degree
`0`. The heart is `DerivedCategory.heartSingleFunctor`. -/
noncomputable def heartCohIso :
    letI := heartSingleFunctor A
    t.heartCoh A ≅ homologyFunctor A 0 :=
  letI := heartSingleFunctor A
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (t.heartCoh A) (singleFunctorCompHomologyFunctorIso A 0).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (t.heartCohCompιHeart A) (homologyFunctor A 0) ≪≫
    cohCompHomologyFunctorIso 0

variable (A) in
/-- **The functors `H^n` with values in the heart `A` of the derived category are the homology
functors.** The heart is `DerivedCategory.heartSingleFunctor`. -/
noncomputable def shiftHeartCohIso (n : ℤ) :
    letI := heartSingleFunctor A
    (t.heartCoh A).shift n ≅ homologyFunctor A n :=
  letI := heartSingleFunctor A
  Functor.isoWhiskerLeft (shiftFunctor _ n) (heartCohIso A) ≪≫ (homologyFunctor A 0).isoShift n

/-- The isomorphisms are compatible with the maps `H^a(X) ⟶ H^{a + n}(Y)` given by `f : X ⟶ Y⟦n⟧`.
The connecting maps of the long exact sequences are maps of this kind. -/
theorem shiftHeartCohIso_shiftMap {X Y : DerivedCategory A} {n : ℤ} (f : X ⟶ Y⟦n⟧) (a a' : ℤ)
    (h : n + a = a') :
    letI := heartSingleFunctor A
    (t.heartCoh A).shiftMap f a a' h ≫ (shiftHeartCohIso A a').hom.app Y =
      (shiftHeartCohIso A a).hom.app X ≫ (homologyFunctor A 0).shiftMap f a a' h := by
  let := heartSingleFunctor A
  let F := homologyFunctor A 0
  let e := heartCohIso A
  let α := (shiftFunctorAdd' (DerivedCategory A) n a a' h).inv.app Y
  have h1 : ((t.heartCoh A).shift a).map f ≫ (shiftHeartCohIso A a).hom.app (Y⟦n⟧) =
    (shiftHeartCohIso A a).hom.app X ≫ (F.shift a).map f := (shiftHeartCohIso A a).hom.naturality f
  have h2 : ((t.heartCoh A).shiftIso n a a' h).hom.app Y = (t.heartCoh A).map α :=
    Category.id_comp _
  have h3 : (t.heartCoh A).map α ≫ (shiftHeartCohIso A a').hom.app Y =
      (shiftHeartCohIso A a).hom.app (Y⟦n⟧) ≫ (F.shiftIso n a a' h).hom.app Y := by
    change (t.heartCoh A).map α ≫ e.hom.app _ ≫ (F.isoShift a').hom.app Y =
      (e.hom.app _ ≫ (F.isoShift a).hom.app _) ≫ _
    rw [Category.assoc, ← F.map_shiftFunctorAdd'_inv_comp_isoShift, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ _) (e.hom.naturality α)
  dsimp only [Functor.shiftMap]
  rw [Category.assoc, h2, h3, ← Category.assoc, h1, Category.assoc]

end DerivedCategory
