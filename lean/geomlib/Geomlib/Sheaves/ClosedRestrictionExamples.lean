/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ClosedRestriction

/-!
# The inverse image and the restriction to closed subsets, examples

* `ModuleSheaf.isIso_presheafToSheaf_map_iff`: a morphism of presheaves becomes an isomorphism of
  the associated sheaves if and only if it is an isomorphism on the stalks.
* `ModuleSheaf.isIso_toRestrictClosed_top`, `ModuleSheaf.isZero_restrictClosed_bot`: `F^X = F` and
  `F^∅ = 0`.
* `ModuleSheaf.isIso_restrictDiffMap_sup_inf`: excision for the kernels of `F^Z ⟶ F^{Z'}`.
* `ModuleSheaf.ext_eq_zero_of_isClosed_singleton`: `Extⁿ(F, G) = 0` for a sheaf `G` at a closed
  point, if the stalk of `F` at this point is zero.
* `ModuleSheaf.Sierpinski.exists_extClass_ne_zero`: the space with an open point and a closed point.
  There is an extension that does not split of a sheaf at the closed point by a sheaf that is zero
  at the closed point. So in `ModuleSheaf.ext_eq_zero_of_supportedOn` one cannot interchange the
  hypotheses on `F` and `G`.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian

universe u

namespace ModuleSheaf

section General

variable {k : Type u} [Ring k] {X : TopCat.{u}}

/-- **Example** for `ModuleSheaf.presheafToSheafStalkIso`. -/
theorem isIso_presheafToSheaf_map_iff {P Q : TopCat.Presheaf (ModuleCat.{u} k) X} (φ : P ⟶ Q) :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map φ) ↔
      ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor _ x).map φ) := by
  rw [isIso_iff_stalk]
  exact forall_congr' fun x => NatIso.isIso_map_iff (presheafToSheafStalkIso k x) φ

/-- **Example** for `CategoryTheory.Adjunction.right_adjoint_linear`: the skyscraper sheaf is a
linear functor of the module. -/
theorem linear_skyscraperSheafFunctor {k : Type u} [CommRing k] {S : Type u} [TopologicalSpace S]
    (x : TopCat.of S) [∀ U : Opens (TopCat.of S), Decidable (x ∈ U)] :
    (skyscraperSheafFunctor x : ModuleCat.{u} k ⥤ ModuleSheaf k (TopCat.of S)).Linear k :=
  have : (TopCat.Sheaf.forget (ModuleCat.{u} k) (TopCat.of S) ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).Linear k :=
    inferInstanceAs ((stalk k x).Linear k)
  (stalkSkyscraperSheafAdjunction x).right_adjoint_linear k

/-- `F^X = F`. -/
theorem isIso_toRestrictClosed_top (F : ModuleSheaf k X) :
    IsIso ((toRestrictClosed k (⊤ : Closeds X)).app F) :=
  (isIso_toRestrictClosed_iff _ _).2 fun _ hx => absurd trivial hx

/-- `F^∅ = 0`. -/
theorem isZero_restrictClosed_bot (F : ModuleSheaf k X) :
    IsZero ((restrictClosed k (⊥ : Closeds X)).obj F) :=
  (isZero_iff_stalk _).2 fun x => supportedOn_restrictClosed (⊥ : Closeds X) F x fun h => h

/-- **Example** for `ModuleSheaf.isIso_restrictDiffMap`: excision. The kernel of
`F^{Z ∪ W} ⟶ F^W` is the kernel of `F^Z ⟶ F^{Z ∩ W}`. -/
theorem isIso_restrictDiffMap_sup_inf (Z W : Closeds X) :
    IsIso (restrictDiffMap k (le_sup_right : W ≤ Z ⊔ W) (inf_le_left : Z ⊓ W ≤ Z)
      le_sup_left inf_le_right) :=
  isIso_restrictDiffMap _ _ _ _ <| by
    ext x
    simp only [Closeds.coe_sup, Closeds.coe_inf, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    tauto

/-- **Example** for `ModuleSheaf.restrictClosedFunctor`: the restrictions `F^Z ⟶ F^{Z'} ⟶ F^{Z''}`
for closed subsets `Z'' ⊆ Z' ⊆ Z`. -/
example {Z Z' Z'' : Closeds X} (h : Z' ≤ Z) (h' : Z'' ≤ Z') (F : ModuleSheaf k X) :
    ((restrictClosedFunctor k X).map (homOfLE h).op).app F ≫
        ((restrictClosedFunctor k X).map (homOfLE h').op).app F =
      ((restrictClosedFunctor k X).map (homOfLE (h'.trans h)).op).app F := by
  rw [← NatTrans.comp_app, ← Functor.map_comp]
  rfl

/-- **Example** for `ModuleSheaf.ext_eq_zero_of_supportedOn`. Let the sheaf `G` be zero outside the
closed point `p`. If the stalk of `F` at `p` is zero, then `Extⁿ(F, G) = 0`. -/
theorem ext_eq_zero_of_isClosed_singleton {p : X} (hp : IsClosed ({p} : Set X))
    {F G : ModuleSheaf k X} (hF : IsZero ((stalk k p).obj F))
    (hG : supportedOn k ({p} : Set X) G) {n : ℕ} (a : Ext.{u} F G n) : a = 0 := by
  refine ext_eq_zero_of_supportedOn hp (fun x hx => ?_) hG a
  obtain rfl : x = p := by simpa using hx
  exact hF

end General

/-! ### The space with an open point and a closed point -/

namespace Sierpinski

variable (k : Type) [Ring k]

/-- The point `False` of the space `Prop` is closed. The point `True` is open. -/
theorem isClosed_singleton_false : IsClosed ({False} : Set (TopCat.of Prop)) := by
  have h : ({False} : Set Prop) = {True}ᶜ := by
    ext p
    by_cases hp : p <;> simp [hp]
  exact h ▸ isOpen_singleton_true.isClosed_compl

/-- The closed point. -/
def closedPoint : Closeds (TopCat.of Prop) := ⟨{False}, isClosed_singleton_false⟩

theorem eq_top_of_false_mem {U : Opens (TopCat.of Prop)} (h : False ∈ U) : U = ⊤ := by
  have h1 : (U : Set Prop) ∈ 𝓝 False := U.isOpen.mem_nhds h
  rw [nhds_false] at h1
  exact Opens.ext (Filter.mem_top.1 h1)

open scoped Classical in
/-- The direct image of `k` under the inclusion of the open point. Its sections are `k` over every
open set that is not empty. -/
noncomputable def openPointSheaf : ModuleSheaf k (TopCat.of Prop) :=
  (skyscraperSheafFunctor (X := TopCat.of Prop) True).obj (ModuleCat.of k k)

variable {k}

/-- Every morphism to `openPointSheaf` from a sheaf at the closed point is zero. -/
theorem hom_eq_zero {G : ModuleSheaf k (TopCat.of Prop)}
    (hG : supportedOn k (closedPoint : Set (TopCat.of Prop)) G) (φ : G ⟶ openPointSheaf k) :
    φ = 0 := by
  classical
  have h : IsZero ((stalk k (X := TopCat.of Prop) True).obj G) := hG True (by simp [closedPoint])
  let e := (stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} k) (X := TopCat.of Prop)
    True).homEquiv G (ModuleCat.of k k)
  exact e.symm.injective (h.eq_of_src _ _)

/-- The stalk of `openPointSheaf` at the closed point is not zero. -/
theorem not_isZero_stalk [Nontrivial k] :
    ¬ IsZero ((stalk k (X := TopCat.of Prop) False).obj (openPointSheaf k)) := fun h => by
  classical
  have h0 (t : (openPointSheaf k).presheaf.obj (op ⊤)) : t = 0 := by
    have h1 : (openPointSheaf k).presheaf.germ ⊤ False trivial = 0 := h.eq_of_tgt _ _
    obtain ⟨W, hW, i, j, h3⟩ := (openPointSheaf k).presheaf.germ_eq False trivial trivial t 0
      (by rw [h1]; rfl)
    obtain rfl := eq_top_of_false_mem hW
    rw [Subsingleton.elim i (𝟙 _), Subsingleton.elim j (𝟙 _), op_id,
      CategoryTheory.Functor.map_id] at h3
    exact h3
  have h1 : Subsingleton ((openPointSheaf k).presheaf.obj (op ⊤)) :=
    ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  have h2 : (skyscraperPresheaf (X := TopCat.of Prop) True (ModuleCat.of k k)).obj (op ⊤) =
      ModuleCat.of k k := ite_eq_left (Opens.mem_top _)
  have h3 : IsZero ((openPointSheaf k).presheaf.obj (op ⊤)) := ModuleCat.isZero_of_subsingleton _
  have h4 : IsZero (ModuleCat.of k k) := h2 ▸ h3
  exact one_ne_zero (α := k) ((ModuleCat.subsingleton_of_isZero h4).elim (1 : k) 0)

/-- If the class of a short exact sequence is zero and every morphism `X₃ ⟶ X₂` is zero, then
`X₃ = 0`. -/
private theorem isZero_of_extClass_eq_zero {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C]
    {S : ShortComplex C} (hS : S.ShortExact) (h : hS.extClass = 0)
    (h0 : ∀ φ : S.X₃ ⟶ S.X₂, φ = 0) : IsZero S.X₃ := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1)
    (by rw [h, Ext.comp_zero])
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [h0 φ, Ext.mk₀_zero, Ext.zero_comp] at hx
  exact (IsZero.iff_id_eq_zero _).2 ((Ext.mk₀_eq_zero_iff _).1 hx.symm)

/-- **An extension that does not split**, of a sheaf that is zero outside the closed point by a
sheaf that is zero at the closed point. -/
theorem exists_extClass_ne_zero [Nontrivial k] :
    ∃ (G F : ModuleSheaf k (TopCat.of Prop)) (a : Ext.{0} G F 1),
      supportedOn k (closedPoint : Set (TopCat.of Prop)) G ∧
        supportedOn k (closedPoint : Set (TopCat.of Prop))ᶜ F ∧ a ≠ 0 := by
  let F := openPointSheaf k
  have hS := shortExact_restrictDiffSequence (le_top : closedPoint ≤ ⊤) F
  refine ⟨_, _, hS.extClass, supportedOn_restrictClosed closedPoint F, fun x hx => ?_, fun h => ?_⟩
  · exact supportedOn_restrictDiff (le_top : closedPoint ≤ ⊤) F x fun h => hx h.2
  · have h1 := isIso_toRestrictClosed_top F
    have h2 := isZero_of_extClass_eq_zero hS h fun φ => (cancel_mono
      (inv ((toRestrictClosed k (⊤ : Closeds (TopCat.of Prop))).app F))).1
        ((hom_eq_zero (supportedOn_restrictClosed closedPoint F) _).trans zero_comp.symm)
    have h3 := isIso_stalk_toRestrictClosed closedPoint F (x := False) rfl
    exact not_isZero_stalk (((stalk k (X := TopCat.of Prop) False).map_isZero h2).of_iso
      (@asIso _ _ _ _ _ h3))

end Sierpinski

end ModuleSheaf
