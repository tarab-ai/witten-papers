/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.DerivedAdjunction
import Geomlib.Sheaves.Devissage
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Restriction of diagrams to a part of the index set: an example of dévissage

Let `K` be a part of a partially ordered set `P`, and let `A` be an abelian category. The
restriction of diagrams `(P ⥤ A) ⥤ (K ⥤ A)` is exact, so it acts on the derived categories. For
which diagrams `Y` on `P` is it bijective on the morphisms `X ⟶ Y⟦n⟧`, for all `X` and `n`?

* This is true if `Y` is coinduced from an element `k` of `K`, that is if `Y` has the value `V` at
  all `t ≤ k` and `0` elsewhere: on both sides the morphisms are the morphisms `X(k) ⟶ V⟦n⟧`
  (`CategoryTheory.bijectiveOnTargets_restrictDiagram`).
* For `a ≤ b` in `K` let `Y` be the diagram with the value `V` at the `t` with `t ≤ b` and not
  `t ≤ a`. It is not coinduced, but it has a filtration with two coinduced pieces, up to a shift. So
  the statement is also true for `Y` (`CategoryTheory.bijective_restrict_interval`).

If `K` has only the two elements `a < b`, then the restriction of `Y` to `K` is concentrated in `b`.
-/

open CategoryTheory Limits Pretriangulated ZeroObject

universe w₁ w₂ w₃

namespace CategoryTheory

noncomputable section

variable {K P : Type*} [PartialOrder K] [PartialOrder P] (i : K ↪o P) {A : Type*} [Category* A]
  [Abelian A]

variable (A) in
/-- The restriction of diagrams along an order embedding. -/
abbrev restrictDiagram : (P ⥤ A) ⥤ K ⥤ A :=
  (Functor.whiskeringLeft K P A).obj i.monotone.functor

section Power

variable {α β γ : Type*} {A : Type*} [Category* A] [HasProductsOfShape α A]
  [HasProductsOfShape β A] [HasProductsOfShape γ A]

/-- The morphism between powers of an object given by a map of the index sets. -/
private def pull (V : A) (q : α → β) : (∏ᶜ fun _ : β => V) ⟶ ∏ᶜ fun _ : α => V :=
  Pi.lift fun a => Pi.π (fun _ : β => V) (q a)

private theorem pull_comp (V : A) (q : α → β) (r : γ → α) :
    pull V q ≫ pull V r = pull V (q ∘ r) := by
  refine Pi.hom_ext _ _ fun c => ?_
  simp [pull]

private theorem pull_map {V W : A} (f : V ⟶ W) (q : α → β) :
    pull V q ≫ (Pi.lift fun a => Pi.π (fun _ : α => V) a ≫ f : _ ⟶ ∏ᶜ fun _ : α => W) =
      (Pi.lift fun a => Pi.π (fun _ : β => V) a ≫ f) ≫ pull W q := by
  refine Pi.hom_ext _ _ fun c => ?_
  simp [pull]

private theorem pull_eq_id (V : A) (q : α → α) (h : ∀ a, q a = a) : pull V q = 𝟙 _ := by
  refine Pi.hom_ext _ _ fun c => ?_
  simp [pull, h]

end Power

/-- The restriction of a diagram that is coinduced from an element of `K` is the coinduced diagram
on `K`. -/
def evaluationRightAdjointRestrict (k : K) :
    evaluationRightAdjoint A (i k) ⋙ restrictDiagram i A ≅ evaluationRightAdjoint A k :=
  NatIso.ofComponents (fun V => NatIso.ofComponents (fun t =>
    { hom := pull V fun f : t ⟶ k => i.monotone.functor.map f
      inv := pull V fun f : i t ⟶ i k => homOfLE (i.le_iff_le.1 (leOfHom f))
      hom_inv_id := (pull_comp _ _ _).trans (pull_eq_id _ _ fun _ => rfl)
      inv_hom_id := (pull_comp _ _ _).trans (pull_eq_id _ _ fun _ => rfl) })
    (fun {t t'} x => (pull_comp _ _ _).trans
      (pull_comp V (fun f : t ⟶ k => i.monotone.functor.map f) fun f : t' ⟶ k => x ≫ f).symm))
    (fun f => by
      ext t
      exact (pull_map f _).symm)

section Restrict

variable [HasDerivedCategory.{w₁} (P ⥤ A)] [HasDerivedCategory.{w₂} (K ⥤ A)]
  [HasDerivedCategory.{w₃} A]

/-- Restriction to `K` is bijective on the morphisms to a diagram that is coinduced from an element
of `K`. -/
theorem bijectiveOnTargets_restrictDiagram (k : K) (X : DerivedCategory (P ⥤ A))
    (V : DerivedCategory A) :
    (restrictDiagram i A).mapDerivedCategory.bijectiveOnTargets (𝟙 _)
      ((evaluationRightAdjoint A (i k)).mapDerivedCategory.obj V) (X := X) := by
  let G := (restrictDiagram i A).mapDerivedCategory
  let R := (evaluationRightAdjoint A (i k)).mapDerivedCategory
  let R' := (evaluationRightAdjoint A k).mapDerivedCategory
  let E := ((evaluation K A).obj k).mapDerivedCategory
  let E' := ((evaluation P A).obj (i k)).mapDerivedCategory
  let e : G ⋙ E ≅ E' := Functor.mapDerivedCategoryCompIso _ _
  let e' : R ⋙ G ≅ R' := Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (evaluationRightAdjointRestrict i k)
  refine Functor.bijectiveOnTargets_id_iff.2 fun n => ?_
  let W := (R.obj V)⟦n⟧
  let eW : W ≅ R.obj (V⟦n⟧) := ((R.commShiftIso n).app V).symm
  have h1 : Function.Bijective fun f : X ⟶ W => E'.map f :=
    (evaluationAdjunctionLeft A (i k)).mapDerivedCategory.bijective_map_of_isIso_counit X eW
  have h2 : Function.Bijective fun f : G.obj X ⟶ G.obj W => E.map f :=
    (evaluationAdjunctionLeft A k).mapDerivedCategory.bijective_map_of_isIso_counit _
      (G.mapIso eW ≪≫ e'.app _)
  have h3 : Function.Bijective fun f : X ⟶ W => G.map f := by
    refine (h2.of_comp_iff' _).1 ?_
    have h4 : (fun f : G.obj X ⟶ G.obj W => E.map f) ∘ (fun f : X ⟶ W => G.map f) =
        ((e.app X).homCongr (e.app W)).symm ∘ fun f : X ⟶ W => E'.map f := by
      ext f
      exact (NatIso.naturality_1 e.symm f).symm
    rw [h4]
    exact (Equiv.bijective _).comp h1
  exact ((G.commShiftIso n).app (R.obj V)).homToEquiv.bijective.comp h3

end Restrict

/-! ### A diagram with values at the points between `a` and `b` -/

/-- For `a ≤ b` the morphism from the diagram with value `V` at all `t ≤ b` to the diagram with
value `V` at all `t ≤ a`. -/
def coinducedMap {a b : P} (h : a ≤ b) (V : A) :
    (evaluationRightAdjoint A b).obj V ⟶ (evaluationRightAdjoint A a).obj V where
  app t := pull V fun f : t ⟶ a => f ≫ homOfLE h
  naturality t t' x := (pull_comp V (fun f : t' ⟶ b => x ≫ f) _).trans
    (pull_comp V (fun f : t ⟶ a => f ≫ homOfLE h) fun f : t' ⟶ a => x ≫ f).symm

theorem isIso_coinducedMap_app {a b : P} (h : a ≤ b) (V : A) {t : P} (ht : t ≤ a) :
    IsIso ((coinducedMap h V).app t) :=
  ⟨pull V fun _ : t ⟶ b => homOfLE ht, (pull_comp _ _ _).trans (pull_eq_id _ _ fun _ => rfl),
    (pull_comp _ _ _).trans (pull_eq_id _ _ fun _ => rfl)⟩

theorem isZero_coinduced_obj {a : P} (V : A) {t : P} (ht : ¬ t ≤ a) :
    IsZero (((evaluationRightAdjoint A a).obj V).obj t) := by
  have : IsEmpty (t ⟶ a) := ⟨fun f => ht (leOfHom f)⟩
  rw [IsZero.iff_id_eq_zero]
  exact Pi.hom_ext _ _ fun f => isEmptyElim f

instance {a b : P} (h : a ≤ b) (V : A) : Epi (coinducedMap h V) := by
  refine (NatTrans.epi_iff_epi_app _).2 fun t => ?_
  by_cases ht : t ≤ a
  · have := isIso_coinducedMap_app h V ht
    infer_instance
  · exact (isZero_coinduced_obj V ht).epi _

/-- The short exact sequence of the kernel of `coinducedMap h V`. The kernel is the diagram with the
value `V` at the `t` with `t ≤ b` and not `t ≤ a`, and `0` at the other `t`. -/
abbrev intervalComplex {a b : P} (h : a ≤ b) (V : A) : ShortComplex (P ⥤ A) :=
  .mk (kernel.ι (coinducedMap h V)) (coinducedMap h V) (kernel.condition _)

theorem shortExact_intervalComplex {a b : P} (h : a ≤ b) (V : A) :
    (intervalComplex h V).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)

theorem isZero_kernel_coinducedMap_obj {a b : P} (h : a ≤ b) (V : A) {t : P}
    (ht : t ≤ a ∨ ¬ t ≤ b) : IsZero ((kernel (coinducedMap h V)).obj t) := by
  have hS := (shortExact_intervalComplex h V).map_of_exact ((evaluation P A).obj t)
  obtain ht | ht := ht
  · exact hS.isIso_g_iff.1 (isIso_coinducedMap_app h V ht)
  · have := hS.mono_f
    exact IsZero.of_mono (((evaluation P A).obj t).map (kernel.ι (coinducedMap h V)))
      (isZero_coinduced_obj V ht)

theorem nonempty_kernel_coinducedMap_obj_iso {a b : P} (h : a ≤ b) (V : A) {t : P} (ha : ¬ t ≤ a)
    (hb : t ≤ b) : Nonempty ((kernel (coinducedMap h V)).obj t ≅ V) := by
  have hS := (shortExact_intervalComplex h V).map_of_exact ((evaluation P A).obj t)
  have : IsIso (((evaluation P A).obj t).map (kernel.ι (coinducedMap h V))) :=
    hS.isIso_f_iff.2 (isZero_coinduced_obj V ha)
  let : Unique (t ⟶ b) := ⟨⟨homOfLE hb⟩, fun _ => rfl⟩
  exact ⟨asIso (((evaluation P A).obj t).map (kernel.ι (coinducedMap h V))) ≪≫
    productUniqueIso fun _ : t ⟶ b => V⟩

variable [HasDerivedCategory.{w₁} (P ⥤ A)] [HasDerivedCategory.{w₂} (K ⥤ A)]
  [HasDerivedCategory.{w₃} A]

open DerivedCategory

/-- **Restriction to a part of the index set.** Let `a ≤ b` be elements of `K`, and let `Y` be the
diagram on `P` with the value `V` at the `t` with `t ≤ b` and not `t ≤ a`, and `0` elsewhere. Then
the restriction to `K` gives a bijection from the morphisms `X ⟶ Y⟦n⟧` in the derived category of
diagrams on `P` to the morphisms between the restrictions. The proof uses the filtration of `Y` with
the two pieces that are coinduced from `a` and from `b`. -/
theorem bijective_restrict_interval {a b : K} (h : a ≤ b) (V : A) (X : DerivedCategory (P ⥤ A))
    (n : ℤ) : Function.Bijective fun α : ShiftedHom X ((singleFunctor _ 0).obj
      (kernel (coinducedMap (i.monotone h) V))) n =>
        α.map (restrictDiagram i A).mapDerivedCategory := by
  classical
  let G := (restrictDiagram i A).mapDerivedCategory
  let Q := G.bijectiveOnTargets (𝟙 (G.obj X))
  have hQ (k : K) : Q ((singleFunctor _ 0).obj ((evaluationRightAdjoint A (i k)).obj V)) :=
    Q.prop_of_iso (((evaluationRightAdjoint A (i k)).mapDerivedCategorySingleFunctor 0).app V)
      (bijectiveOnTargets_restrictDiagram i k X _)
  let N : Fin 2 → DerivedCategory (P ⥤ A) :=
    ![((singleFunctor _ 0).obj ((evaluationRightAdjoint A (i a)).obj V))⟦(-1 : ℤ)⟧,
      (singleFunctor _ 0).obj ((evaluationRightAdjoint A (i b)).obj V)]
  let Z := (singleFunctor (P ⥤ A) 0).obj (kernel (coinducedMap (i.monotone h) V))
  let Y (U : Set (Fin 2)) : DerivedCategory (P ⥤ A) := if 0 ∈ U then Z else if 1 ∈ U then N 1 else 0
  have h0 {U : Set (Fin 2)} (hU : 0 ∈ U) : Y U = Z := ite_eq_left hU
  have h1 {U : Set (Fin 2)} (hU : 0 ∉ U) (hU' : 1 ∈ U) : Y U = N 1 :=
    (ite_eq_right hU).trans (ite_eq_left hU')
  have h2 {U : Set (Fin 2)} (hU : 0 ∉ U) (hU' : 1 ∉ U) : Y U = 0 :=
    (ite_eq_right hU).trans (ite_eq_right hU')
  have key : Q (Y Set.univ) := by
    refine Q.prop_of_filtration (Y := Y) (N := N) ?_ ?_ ?_ isUpperSet_univ
    · rw [h2 (Set.notMem_empty _) (Set.notMem_empty _)]
      exact isZero_zero _
    · intro U I hU hI
      obtain rfl | rfl : I = 0 ∨ I = 1 := by lia
      · have h3 : (0 : Fin 2) ∉ U \ {0} := fun h4 => h4.2 rfl
        have h4 : (1 : Fin 2) ∈ U \ {0} := ⟨hU (Fin.zero_le 1) hI.1, by decide⟩
        rw [h0 hI.1, h1 h3 h4]
        exact ⟨_, _, _, inv_rot_of_distTriang _
          (shortExact_intervalComplex (i.monotone h) V).singleTriangle_distinguished⟩
      · have h3 : (0 : Fin 2) ∉ U := fun h4 => absurd (hI.2 h4 (Fin.zero_le 1)) (by decide)
        have h4 : (0 : Fin 2) ∉ U \ {1} := fun h4 => h3 h4.1
        have h5 : (1 : Fin 2) ∉ U \ {1} := fun h4 => h4.2 rfl
        rw [h1 h3 hI.1, h2 h4 h5]
        exact ⟨_, _, _, contractible_distinguished _⟩
    · intro I
      fin_cases I
      · exact Q.le_shift (-1 : ℤ) _ (hQ a)
      · exact hQ b
  rw [h0 (Set.mem_univ 0)] at key
  exact Functor.bijectiveOnTargets_id_iff.1 key n

/-- The other variable: the evaluation at `c` is bijective on the morphisms from a diagram that is
induced from `c`, that is with the value `V` at all `t ≥ c` and `0` elsewhere. -/
example (c : P) (V : DerivedCategory A) (Y : DerivedCategory (P ⥤ A)) (n : ℤ) :
    Function.Bijective fun α : ShiftedHom
      ((evaluationLeftAdjoint A c).mapDerivedCategory.obj V) Y n =>
        α.map ((evaluation P A).obj c).mapDerivedCategory :=
  Functor.bijectiveOnSources_id_iff.1
    ((evaluationAdjunctionRight A c).mapDerivedCategory.bijectiveOnSources_obj V Y) n

end

end CategoryTheory
