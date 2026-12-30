/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Wedge
import Geomlib.Sheaves.DeRhamComparison

/-!
# The product of forms and the composition of shifted morphisms

Let `η` be a closed form of degree `p` on `M` with values in `𝕜 = ℝ` or `ℂ`. The product `ω ↦ η ∧ ω`
on the forms with values in `F` is a cocycle of degree `p` from the complex of the smooth forms to
itself. So it gives a shifted endomorphism `F ⟶ F⟦p⟧` of the constant sheaf `F`, the class of `η`.
De Rham's map takes the product of forms to the composition with this class.

## The sign convention

Let `ω` have degree `n`. In Mathlib `f.comp g h` is the shifted morphism `f`, followed by the
shifted morphism `g`. The convention is

  `[η ∧ ω] = [ω].comp [η]`: first the class of `ω`, then the class of `η`, and no sign.

So the factors change their places, as for the composition `η ∘ ω` of maps. The form `η` of the
cocycle stands on the left of the product, and the rule of Leibniz is
`d (η ∧ ω) = dη ∧ ω + (-1) ^ p η ∧ dω`. Its sign is the sign in the definition of a cocycle of
degree `p` in Mathlib, so no sign is put in by hand. In `Geomlib.Sheaves.DeRhamWedgeExamples` the
convention is tested in odd degree, for the forms `dθ₁` and `dθ₂` on the torus:
`[dθ₂].comp [dθ₁]` is the class of `dθ₁ ∧ dθ₂`, which is not zero, and `[dθ₁].comp [dθ₂]` is its
negative.

## Main definitions

* `DeRhamSheaf.wedgeCocycle F η`: the product with `η` as a cocycle of degree `p`.
* `DeRhamSheaf.wedgeClass F η`: the shifted endomorphism of the constant sheaf `F` that it gives.

## Main results

* `DeRhamSheaf.deRhamMap_mwedge`: `[η ∧ ω] = [ω].comp [η]` for a closed form `ω` on an open set `O`,
  where `[η]` is `wedgeClass F η`.
* `DeRhamSheaf.freeTopIso_comp_wedgeClass`, `DeRhamSheaf.deRhamEquiv_mk`: for `F = 𝕜` the shifted
  endomorphism `wedgeClass 𝕜 η` is the class of `η` under de Rham's theorem.
* `DeRhamSheaf.wedgeClass_comp_wedgeClass`: the convention for two closed forms with values in `𝕜`.
-/

open CategoryTheory Limits TopologicalSpace Opposite Set Abelian DerivedCategory
open CochainComplex.HomComplex
open ContinuousAlternatingMap (wedge castDegree)
open scoped Topology

universe u v w

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Shifted morphisms and an isomorphism in the middle. -/
theorem CategoryTheory.ShiftedHom.comp_conj {C : Type*} [Category* C] [HasShift C ℤ] {X K A : C}
    {a b c : ℤ} (e : K ≅ A) (f : ShiftedHom X A a) (z : ShiftedHom A A b) (h : b + a = c) :
    ShiftedHom.comp (Y := K) (Z := K) (f ≫ e.inv⟦a⟧') (e.hom ≫ z ≫ e.inv⟦b⟧') h =
      f.comp z h ≫ e.inv⟦c⟧' := by
  have h1 := (shiftFunctorAdd' C b a c h).inv.naturality e.inv
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc, Functor.comp_map] at h1 ⊢
  rw [← h1, ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp]

namespace DeRhamSheaf

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {F : Type u} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {𝕜 : Type u} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {n p : ℕ}

/-! ### The product with a closed form as a cocycle -/

variable (F) in
/-- The product with a smooth form `η` as a morphism of sheaves. -/
noncomputable def wedgeHom (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) (n : ℕ) :
    sheaf I M F 𝕜 n ⟶ sheaf I M F 𝕜 (n + p) :=
  ⟨{ app V := ModuleCat.ofHom
      { toFun := fun s => ⟨fun x => (wedge (η.1 x : E [⋀^Fin p]→L[ℝ] 𝕜)
            (s.1 x : E [⋀^Fin n]→L[ℝ] F) : E [⋀^Fin (n + p)]→L[ℝ] F), by
          obtain ⟨ω, h, h'⟩ := s.2
          exact ⟨mwedge η.1 ω, (η.2.1.mono (subset_univ _)).mwedge h, fun x => by
            rw [mwedge, h' x]⟩⟩
        map_add' := fun s t => Subtype.ext (funext fun x =>
          ContinuousAlternatingMap.wedge_add (E := E) (η.1 x : E [⋀^Fin p]→L[ℝ] 𝕜)
            (s.1 x : E [⋀^Fin n]→L[ℝ] F) (t.1 x : E [⋀^Fin n]→L[ℝ] F))
        map_smul' := fun c s => Subtype.ext (funext fun x =>
          ContinuousAlternatingMap.wedge_smul (E := E) c (η.1 x : E [⋀^Fin p]→L[ℝ] 𝕜)
            (s.1 x : E [⋀^Fin n]→L[ℝ] F)) }
     naturality := fun _ _ _ => rfl }⟩

/-- The section given by `ω` goes to the section given by `η ∧ ω`. -/
theorem wedgeHom_mk (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) {V : Opens M}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : ContMDiffFormOn I ∞ ω V) :
    (wedgeHom F η n).hom.app (op V) (mk 𝕜 h) = mk 𝕜 ((η.2.1.mono (subset_univ _)).mwedge h) := rfl

variable (F) in
/-- The product with `η` as a cochain of degree `p` of the complex of sheaves. -/
noncomputable def wedgeCochain (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) :
    Cochain (complex I M F 𝕜) (complex I M F 𝕜) p :=
  .mk fun q q' h =>
    if hq : 0 ≤ q then
      ((complex I M F 𝕜).XIsoOfEq (Int.toNat_of_nonneg hq).symm).hom ≫
        (complexXIso I M F 𝕜 q.toNat).hom ≫ wedgeHom F η q.toNat ≫
          (complexXIso I M F 𝕜 (q.toNat + p)).inv ≫ ((complex I M F 𝕜).XIsoOfEq (by lia)).hom
    else 0

/-- The cochain in degree `n` is the product with `η` on the sheaf of the forms of degree `n`. -/
theorem wedgeCochain_v (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) (n : ℕ) :
    (wedgeCochain F η).v n (n + p : ℕ) (Nat.cast_add n p).symm =
      (complexXIso I M F 𝕜 n).hom ≫ wedgeHom F η n ≫ (complexXIso I M F 𝕜 (n + p)).inv := by
  have h : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [wedgeCochain, Cochain.mk_v, dite_eq_left h]
  refine (Category.id_comp _).trans ?_
  exact congrArg ((complexXIso I M F 𝕜 n).hom ≫ ·)
    (congrArg (wedgeHom F η n ≫ ·) (Category.comp_id _))

/-- The cochain maps the section given by `ω` to the section given by `η ∧ ω`. The degree of the
product is any number `m` with `n + p = m`. -/
theorem cochainApply_wedgeCochain (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) {V : Opens M}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : ContMDiffFormOn I ∞ ω V) {m : ℕ}
    (hm : n + p = m) : ModuleSheaf.cochainApply (X := TopCat.of M) (wedgeCochain F η) V n m
      ((Nat.cast_add n p).symm.trans (congrArg _ hm)) (complexMk 𝕜 h) =
        complexMk 𝕜 (((η.2.1.mono (subset_univ _)).mwedge h).mcastDegree hm) := by
  subst hm
  refine (congrArg (fun φ : (complex I M F 𝕜).X n ⟶ (complex I M F 𝕜).X (n + p : ℕ) =>
    φ.hom.app (op V) (complexMk 𝕜 h)) (wedgeCochain_v η n)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  exact congrArg (fun s => (complexXIso I M F 𝕜 (n + p)).inv.hom.app (op V)
    ((wedgeHom F η n).hom.app (op V) s)) (complexXIso_complexMk h)

/-- The exterior derivative of the product with a closed form. -/
theorem mextDeriv_mwedge_of_closed (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) {V : Opens M}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : ContMDiffFormOn I ∞ ω V) {x : M}
    (hx : x ∈ V) : mextDeriv I (mwedge η.1 ω) x =
      (-1 : ℝ) ^ p • mcastDegree (by lia) (mwedge η.1 (mextDeriv I ω)) x := by
  rw [mextDeriv_mwedge (η.2.1.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
    (h.mdifferentiableFormAt V.isOpen (by simp) hx), mwedge, η.2.2 x (mem_univ x)]
  refine (congrArg (· + _) ?_).trans (zero_add _)
  exact ContinuousAlternatingMap.zero_wedge (E := E) (ω x : E [⋀^Fin n]→L[ℝ] F)

/-- The product of closed forms is closed. -/
theorem mcastDegree_mwedge_mem_closedForms (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M)))
    {O : Opens M} (ω : closedForms I F n 𝕜 O.isOpen) {m : ℕ} (hm : n + p = m) :
    mcastDegree hm (mwedge η.1 ω.1) ∈ closedForms I F m 𝕜 O.isOpen := by
  subst hm
  refine ⟨(η.2.1.mono (subset_univ _)).mwedge ω.2.1, fun x hx => ?_⟩
  refine (mextDeriv_mwedge_of_closed η ω.2.1 hx).trans ?_
  rw [mcastDegree, mwedge, ω.2.2 x hx]
  refine (congrArg _ ((congrArg _ (ContinuousAlternatingMap.wedge_zero (E := E)
    (η.1 x : E [⋀^Fin p]→L[ℝ] 𝕜))).trans (_root_.map_zero _))).trans (smul_zero _)

omit [IsScalarTower ℝ 𝕜 F] in
private theorem hom_ext_complexMk {q : ℤ} {φ ψ : (complex I M F 𝕜).X n ⟶ (complex I M F 𝕜).X q}
    (h : ∀ (V : Opens M) (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
      (hω : ContMDiffFormOn I ∞ ω V), φ.hom.app (op V) (complexMk 𝕜 hω) =
        ψ.hom.app (op V) (complexMk 𝕜 hω)) : φ = ψ := by
  ext V s
  obtain ⟨ω, hω, rfl⟩ := exists_complexMk_eq s
  exact h _ ω hω

omit [IsScalarTower ℝ 𝕜 F] in
private theorem complexMk_add {V : Opens M} {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ContMDiffFormOn I ∞ ω V) (h' : ContMDiffFormOn I ∞ ω' V) :
    complexMk 𝕜 h + complexMk 𝕜 h' = complexMk 𝕜 (h.add h') :=
  (map_add ((complexXIso I M F 𝕜 n).inv.hom.app (op V)).hom (mk 𝕜 h) (mk 𝕜 h')).symm

/-- The rule of Leibniz for the cochain. -/
private theorem wedgeCochain_comp_d (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) (n : ℕ) :
    (wedgeCochain F η).v n (n + p : ℕ) (Nat.cast_add n p).symm ≫
        (complex I M F 𝕜).d (n + p : ℕ) (n + p + 1 : ℕ) =
      (p : ℤ).negOnePow • (complex I M F 𝕜).d n (n + 1 : ℕ) ≫
        (wedgeCochain F η).v (n + 1 : ℕ) (n + p + 1 : ℕ) (by lia) := by
  -- the values on the sections
  have h1 {V : Opens M} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
      (hω : ContMDiffFormOn I ∞ ω V) : ((wedgeCochain F η).v n (n + p : ℕ)
        (Nat.cast_add n p).symm ≫ (complex I M F 𝕜).d (n + p : ℕ) (n + p + 1 : ℕ)).hom.app (op V)
          (complexMk 𝕜 hω) = complexMk 𝕜 (((η.2.1.mono (subset_univ _)).mwedge hω).mextDeriv
            V.isOpen le_rfl) :=
    (ConcreteCategory.comp_apply _ _ _).trans ((congrArg _
      (cochainApply_wedgeCochain η hω rfl)).trans (sectionD_complexMk _))
  have h2 {V : Opens M} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
      (hω : ContMDiffFormOn I ∞ ω V) : ((complex I M F 𝕜).d n (n + 1 : ℕ) ≫
        (wedgeCochain F η).v (n + 1 : ℕ) (n + p + 1 : ℕ) (by lia)).hom.app (op V)
          (complexMk 𝕜 hω) = complexMk 𝕜 (((η.2.1.mono (subset_univ _)).mwedge
            (hω.mextDeriv V.isOpen le_rfl)).mcastDegree (by lia)) :=
    (ConcreteCategory.comp_apply _ _ _).trans ((congrArg _ (sectionD_complexMk hω)).trans
      (cochainApply_wedgeCochain η _ (by lia)))
  rcases Nat.even_or_odd p with hp | hp
  · rw [Int.negOnePow_even _ ((Int.even_natCast p).2 hp), one_smul]
    refine hom_ext_complexMk fun V ω hω => (h1 hω).trans (Eq.trans ?_ (h2 hω).symm)
    refine complexMk_eq_complexMk_iff.2 fun x hx => (mextDeriv_mwedge_of_closed η hω hx).trans ?_
    rw [hp.neg_one_pow, one_smul]
  · rw [Int.negOnePow_odd _ ((Int.odd_natCast p).2 hp), Units.neg_smul, one_smul,
      ← add_eq_zero_iff_eq_neg]
    refine hom_ext_complexMk fun V ω hω => ?_
    refine (congrArg₂ (· + ·) (h1 hω) (h2 hω)).trans ((complexMk_add _ _).trans
      (complexMk_eq_zero_iff.2 fun x hx => ?_))
    refine (congrArg (· + _) (mextDeriv_mwedge_of_closed η hω hx)).trans ?_
    rw [hp.neg_one_pow, neg_smul, one_smul]
    exact neg_add_cancel _

variable (F) in
/-- **The product with a closed form `η` of degree `p`** is a cocycle of degree `p`. The sign of the
rule of Leibniz is the sign in the definition of a cocycle. -/
noncomputable def wedgeCocycle (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) :
    Cocycle (complex I M F 𝕜) (complex I M F 𝕜) p :=
  .mk (wedgeCochain F η) (p + 1) rfl (by
    refine Cochain.ext _ _ fun q q' h => ?_
    rcases lt_or_ge q 0 with hq | hq
    · exact (isZero_complex_of_neg hq).eq_of_src _ _
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    obtain rfl : q' = (n + p + 1 : ℕ) := by lia
    rw [δ_v _ _ rfl _ _ _ h (n + p : ℕ) (n + 1 : ℕ) (by lia) (by lia), Cochain.zero_v,
      wedgeCochain_comp_d, Int.negOnePow_succ, Units.neg_smul, add_neg_cancel])

/-! ### The class of the product -/

section Class

variable [FiniteDimensional ℝ E] [CompleteSpace F]
  [HasDerivedCategory.{w} (ModuleSheaf 𝕜 (TopCat.of M))]

variable (F) in
/-- **The product with `η` as a shifted endomorphism** of the constant sheaf `F`. -/
noncomputable def wedgeClass (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) :
    ShiftedHom ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
        ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F)))
      ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
        ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F))) (p : ℤ) :=
  (augmentationIso I M F 𝕜).hom ≫ (wedgeCocycle F η).derivedClass ≫
    (augmentationIso I M F 𝕜).inv⟦(p : ℤ)⟧'

/-- **The product with a closed form is the composition with its class**: `[η ∧ ω] = η ∘ [ω]` for
every closed form `ω` on an open set `O`. On the right stands the class of `ω`, followed by the
class of `η`, and there is no sign, whatever the degrees are. The degree of the product is any
number `m` with `n + p = m`. -/
theorem deRhamMap_mcastDegree_mwedge (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M)))
    (O : Opens M) (ω : closedForms I F n 𝕜 O.isOpen) {m : ℕ} (hm : n + p = m) :
    deRhamMap O m (.mk ⟨_, mcastDegree_mwedge_mem_closedForms η ω hm⟩) =
      (deRhamMap O n (.mk ω)).comp (wedgeClass F η)
        ((add_comm _ _).trans ((Nat.cast_add n p).symm.trans (congrArg _ hm))) := by
  have h : (n : ℤ) + p = m := (Nat.cast_add n p).symm.trans (congrArg _ hm)
  have h1 := ModuleSheaf.sectionClass_cochainApply (X := TopCat.of M) h (wedgeCocycle F η)
    (closedSection O n ω)
  have h2 : closedSection O m ⟨_, mcastDegree_mwedge_mem_closedForms η ω hm⟩ =
      ⟨_, ModuleSheaf.cochainApply_mem_closedSections h (wedgeCocycle F η)
        (closedSection O n ω).2⟩ := Subtype.ext (cochainApply_wedgeCochain η ω.2.1 hm).symm
  refine (closedFormClass_apply O _).trans (Eq.trans ?_ (congrArg (fun x => ShiftedHom.comp x
    (wedgeClass F η) ((add_comm _ _).trans h)) (closedFormClass_apply O ω)).symm)
  rw [h2, h1]
  exact (ShiftedHom.comp_conj (augmentationIso I M F 𝕜) _ _ _).symm

/-- The same for the product in the degree `n + p`. -/
theorem deRhamMap_mwedge (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M)))
    (O : Opens M) (ω : closedForms I F n 𝕜 O.isOpen) :
    deRhamMap O (n + p) (.mk ⟨mwedge η.1 ω.1, mcastDegree_mwedge_mem_closedForms η ω rfl⟩) =
      (deRhamMap O n (.mk ω)).comp (wedgeClass F η)
        ((add_comm _ _).trans (Nat.cast_add n p).symm) :=
  deRhamMap_mcastDegree_mwedge η O ω rfl

end Class

/-! ### The class of the closed form `η` -/

section Scalar

variable (I M 𝕜) in
/-- The constant function `1` as a closed form of degree 0. -/
noncomputable def closedOne : closedForms I 𝕜 0 𝕜 (⊤ : Opens M).isOpen :=
  ⟨mzeroForm I fun _ : M => 1, contMDiffFormOn_const I M 1 _, fun x _ => mextDeriv_const 1 x⟩

/-- The product with `η` of the constant function `1` is `η`. -/
theorem mcastDegree_mwedge_closedOne (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) :
    mcastDegree (zero_add p) (mwedge η.1 (closedOne I M 𝕜).1) = η.1 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (ContinuousAlternatingMap.castDegree_apply (E := E) _ _ _).trans
    ((ContinuousAlternatingMap.wedge_zero_right_apply (E := E) _ _ _).trans (mul_one _))

variable [FiniteDimensional ℝ E] [HasDerivedCategory.{w} (ModuleSheaf 𝕜 (TopCat.of M))]

/-- The class of the constant function `1` is the isomorphism between `P_M` and the constant
sheaf. -/
theorem deRhamMap_closedOne : deRhamMap ⊤ 0 (.mk (closedOne I M 𝕜)) =
    ShiftedHom.mk₀ ((0 : ℕ) : ℤ) Nat.cast_zero ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).map
      (ModuleSheaf.freeTopIso 𝕜 (TopCat.of M)).hom) := by
  let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0
    ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 𝕜))).inv
  let f := (ModuleSheaf.freeTopIso 𝕜 (TopCat.of M)).hom
  have hf : (f ≫ e) ≫ ((CochainComplex.singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
      ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 𝕜))).d 0 (0 + 1) = 0 :=
    (HomologicalComplex.isZero_single_obj_X _ _ _ _ one_ne_zero).eq_of_tgt _ _
  -- the section `1` of the complex belongs to the morphism `f`, followed by the augmentation
  have h1 : ModuleSheaf.freeHomEquiv.symm (closedSection ⊤ 0 (closedOne I M 𝕜)).1 =
      (f ≫ e) ≫ (augmentation I M 𝕜 𝕜).f 0 := by
    refine (AddEquiv.symm_apply_eq _).2 (Eq.symm ?_)
    have h2 : (f ≫ e) ≫ (augmentation I M 𝕜 𝕜).f 0 =
        f ≫ constToSheaf I M 𝕜 𝕜 ≫ (complexXIso I M 𝕜 𝕜 0).inv := by
      refine (Category.assoc _ _ _).trans (congrArg (f ≫ ·) ?_)
      exact (congrArg (e ≫ ·) (HomologicalComplex.mkHomFromSingle_f _ _)).trans
        (Iso.inv_hom_id_assoc _ _)
    rw [h2, ModuleSheaf.freeHomEquiv_comp, ModuleSheaf.freeHomEquiv_freeTopIso_hom]
    exact (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ (constToSheaf_constSection 1))
  refine (closedFormClass_apply ⊤ (closedOne I M 𝕜)).trans ?_
  have h3 : ModuleSheaf.sectionClass (X := TopCat.of M) (A := complex I M 𝕜 𝕜) ⊤ 0
      (closedSection ⊤ 0 (closedOne I M 𝕜)) =
        homClass (f ≫ e) hf ≫ (Q.map (augmentation I M 𝕜 𝕜))⟦(0 : ℤ)⟧' := by
    rw [ModuleSheaf.sectionClass_apply, ← homClass_postcomp]
    congr 1
  have h4 : (Q.map (augmentation I M 𝕜 𝕜))⟦(0 : ℤ)⟧' ≫
      (augmentationIso I M 𝕜 𝕜).inv⟦(0 : ℤ)⟧' = 𝟙 _ :=
    ((shiftFunctor _ (0 : ℤ)).mapIso (augmentationIso I M 𝕜 𝕜)).hom_inv_id
  refine (congrArg (· ≫ _) h3).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (homClass (f ≫ e) hf ≫ ·) h4).trans ((Category.comp_id _).trans ?_)
  exact homClass_single f

/-- **For `F = 𝕜` the shifted endomorphism given by `η` is the class of `η`** under de Rham's
map. -/
theorem freeTopIso_comp_wedgeClass (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) :
    (singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).map
      (ModuleSheaf.freeTopIso 𝕜 (TopCat.of M)).hom ≫ wedgeClass 𝕜 η = deRhamMap ⊤ p (.mk η) := by
  have h1 := deRhamMap_mcastDegree_mwedge η ⊤ (closedOne I M 𝕜) (zero_add p)
  rw [deRhamMap_closedOne, ShiftedHom.mk₀_comp] at h1
  refine h1.symm.trans (congrArg (fun ω => deRhamMap ⊤ p (.mk ω)) (Subtype.ext ?_))
  exact mcastDegree_mwedge_closedOne η

/-- The same for de Rham's equivalence. -/
theorem deRhamEquiv_mk [T2Space M] [SigmaCompactSpace M]
    (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) :
    deRhamEquiv I M 𝕜 𝕜 p (.mk η) = wedgeClass 𝕜 η := by
  refine (deRhamEquiv_apply _).trans
    ((congrArg (_ ≫ ·) (freeTopIso_comp_wedgeClass η).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  exact ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).mapIso
    (ModuleSheaf.freeTopIso 𝕜 (TopCat.of M))).inv_hom_id

/-- **The product of two closed forms is the composition of their classes**:
`[η ∧ ω] = [ω].comp [η]`, that is, first the class of `ω` and then the class of `η`, without a sign.
-/
theorem wedgeClass_comp_wedgeClass (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M)))
    (ω : closedForms I 𝕜 n 𝕜 (isOpen_univ (X := M))) {m : ℕ} (hm : n + p = m) :
    (wedgeClass 𝕜 ω).comp (wedgeClass 𝕜 η)
        ((add_comm _ _).trans ((Nat.cast_add n p).symm.trans (congrArg _ hm))) =
      wedgeClass 𝕜 ⟨_, mcastDegree_mwedge_mem_closedForms (O := ⊤) η ω hm⟩ := by
  let i := (singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).mapIso
    (ModuleSheaf.freeTopIso 𝕜 (TopCat.of M))
  refine (cancel_epi i.hom).1 ?_
  refine Eq.trans ?_ ((deRhamMap_mcastDegree_mwedge η ⊤ ω hm).symm.trans
    (freeTopIso_comp_wedgeClass _).symm)
  refine Eq.trans ?_ (congrArg (fun x => ShiftedHom.comp x (wedgeClass 𝕜 η) _)
    (freeTopIso_comp_wedgeClass ω))
  exact (Category.assoc _ _ _).symm

end Scalar

end DeRhamSheaf
