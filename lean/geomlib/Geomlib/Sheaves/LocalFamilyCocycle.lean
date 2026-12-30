/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.AcyclicComplex
import Geomlib.Sheaves.ConicLocalModel

/-!
# Cocycles between complexes of diagrams as local maps

Let `L` and `L'` be complexes of diagrams of modules on a set of finite sets, for example on the
faces of a simplicial complex. A cocycle `z` of degree `n` from `L` to `L'` gives a closed local map
between the families `ofComplex L` and `ofComplex L'`: on the component at `I` it is
`(-1) ^ (n * dim I)` times `z`. For even `n` there is no sign. The class of this local map is the
class of `z`. So an operator that acts on the modules of `L`, for example the product with a closed
form on the sections on open sets, represents a shifted morphism of complexes of sheaves.

The complex `L` may consist of the sections of a complex of sheaves on a decreasing family of open
sets `O J`. A closed section on a set that contains all `O J` gives then, by restriction, elements
`x J` of `L` that are closed and compatible with the maps of the diagrams. For such a family `x` let
`vertexElement x` be the element of the product of the modules with the components `x J` for the
vertices `J`, and zero for the other faces. It is closed, and its class is the class of the cocycle
from the constant diagram to `L` that is given by `x`.

The sign is tested in degree `1` in `Geomlib.Sheaves.LocalFamilyCocycleExamples`.

## Main definitions

* `ModuleSheaf.sectionDiagram O`: the sections of a sheaf on a decreasing diagram of open sets.
* `FaceDiagram.LocalFamily.ofCocycle z`: a cocycle as a closed local map.
* `FaceDiagram.LocalFamily.ofFromDiagram φ`: a morphism `φ : N ⟶ L.X n` with `φ ≫ d = 0` as a closed
  local map.
* `FaceDiagram.LocalFamily.closedSections L n`: the closed and compatible families of elements.
* `FaceDiagram.LocalFamily.sectionHom x`: the morphism from the constant diagram given by `x`.
* `FaceDiagram.LocalFamily.vertexElement x`: the element with the components `x J` at the vertices.

## Main results

* `ModuleSheaf.quasiIso_sectionDiagram`: the diagram of the sections of a bounded below complex of
  acyclic sheaves does not change under quasi-isomorphisms, up to quasi-isomorphisms.
* `FaceDiagram.LocalFamily.res_mem_closedSections`: the closed sections on an open set that contains
  all sets `O J` give closed and compatible families.
* `FaceDiagram.LocalFamily.homClass_ofCocycle`: the class of `ofCocycle z` is the class of `z`.
* `FaceDiagram.LocalFamily.ofCocycle_vertexElement`: a cocycle maps `vertexElement x` to
  `vertexElement` of the image of `x`, without a sign.
* `FaceDiagram.LocalFamily.constHomClass_ofFromDiagram`,
  `FaceDiagram.LocalFamily.totalHomologyEquiv_vertexElement`: the class of `vertexElement x`.
* `ConicCover.LocalModel.homEquiv_homMap_ofCocycle`,
  `ConicCover.LocalModel.homEquiv_cohomologyMap_vertexElement`: the same for complexes of diagrams
  that represent models of complexes of sheaves.
-/

open CategoryTheory TopologicalSpace Opposite Abelian DerivedCategory LinearMap
open CochainComplex CochainComplex.HomComplex

universe w₁ w₂ w₃ w₄ v u

/-! ### The sections on a diagram of open sets -/

namespace ModuleSheaf

variable {k : Type u} {B : TopCat.{u}} {N : Type v} [PartialOrder N]

section Ring

variable [Ring k]

variable (k) in
/-- **The sections on a decreasing diagram of open sets**: the functor that maps a sheaf `G` to the
diagram `J ↦ G(O_J)`. -/
noncomputable def sectionDiagram (O : N ⥤ (Opens B)ᵒᵖ) : ModuleSheaf k B ⥤ N ⥤ ModuleCat.{u} k :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj O

instance (O : N ⥤ (Opens B)ᵒᵖ) : (sectionDiagram k O).Additive where

end Ring

/-- A quasi-isomorphism between bounded below complexes of acyclic sheaves gives a
quasi-isomorphism of the complexes of diagrams of the sections. -/
theorem quasiIso_sectionDiagram [CommRing k] (O : N ⥤ (Opens B)ᵒᵖ)
    {A A' : CochainComplex (ModuleSheaf k B) ℤ} (a b : ℤ) [A.IsStrictlyGE a] [A'.IsStrictlyGE b]
    (hA : ∀ p J, IsExtAcyclic.{u} ((free k B).obj (O.obj J).unop) (A.X p))
    (hA' : ∀ p J, IsExtAcyclic.{u} ((free k B).obj (O.obj J).unop) (A'.X p))
    (φ : A ⟶ A') [QuasiIso φ] :
    QuasiIso (((sectionDiagram k O).mapHomologicalComplex (.up ℤ)).map φ) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).2 fun J =>
    quasiIso_sections (V := (O.obj J).unop) a b (hA · J) (hA' · J) φ

end ModuleSheaf

namespace FaceDiagram.LocalFamily

variable {ι : Type u} [LinearOrder ι] {R : Type u} [CommRing R]

/-! ### Cocycles as closed local maps -/

section Cocycle

variable {S : Set (Finset ι)} [S.OrdConnected] {M M' : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ}
  {n : ℤ}

private theorem negOnePow_smul_smul {A : Type*} [AddCommGroup A] {a b c : ℤ}
    (h : Even (a + b - c)) (x : A) :
    (a.negOnePow : ℤ) • (b.negOnePow : ℤ) • x = (c.negOnePow : ℤ) • x := by
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, (Int.negOnePow_eq_iff _ _).2 h]

/-- The linear map of a cochain of degree `n` between complexes of diagrams, on the products of the
modules: on the component at `I` it is `(-1) ^ (n * dim I)` times the cochain. -/
noncomputable def cochainTotal (z : HomComplex.Cochain M M' n) :
    (ofComplex M).Total →ₗ[R] (ofComplex M').Total :=
  LinearMap.pi fun I : S => (LinearMap.pi fun q : ℤ => ((n * dim I.1).negOnePow : ℤ) •
    ((z.v (q - n) q (sub_add_cancel q n)).app I).hom ∘ₗ LinearMap.proj (q - n)) ∘ₗ
      (LinearMap.proj I : (ofComplex M).Total →ₗ[R] ∀ q, (M.X q).obj I)

/-- The component of degree `q` over the face `I`. -/
theorem cochainTotal_apply (z : HomComplex.Cochain M M' n) {p q : ℤ} (h : p + n = q)
    (x : (ofComplex M).Total) (I : S) : (cochainTotal z x I : ∀ q, (M'.X q).obj I) q =
      ((n * dim I.1).negOnePow : ℤ) • (z.v p q h).app I ((x I : ∀ q, (M.X q).obj I) p) := by
  obtain rfl : p = q - n := by omega
  rfl

/-- With the signs of `complexProj` there is no sign. -/
theorem complexProj_cochainTotal (z : HomComplex.Cochain M M' n) {p q : ℤ} (h : p + n = q)
    (x : (ofComplex M).Total) :
    complexProj M' q (cochainTotal z x) = cochainMap (z.v p q h) (complexProj M p x) := by
  refine funext fun I => (congrArg _ (cochainTotal_apply z h x I)).trans ?_
  refine Eq.trans ?_ (map_zsmul ((z.v p q h).app I).hom _ _).symm
  exact negOnePow_smul_smul ⟨n * dim I.1, by rw [← h]; ring⟩ _

/-- Two elements of the product are equal if all their projections are equal. -/
theorem ext_complexProj {x y : (ofComplex M).Total}
    (h : ∀ q, complexProj M q x = complexProj M q y) : x = y := by
  refine funext fun I => funext fun q => ?_
  have h1 (z : (M.X q).obj I) : ((q * dim I.1).negOnePow : ℤ) • ((q * dim I.1).negOnePow : ℤ) • z =
      z := (negOnePow_smul_smul (c := 0) ⟨q * dim I.1, by ring⟩ z).trans (one_smul ℤ z)
  exact (h1 _).symm.trans ((congrArg _ (congrFun (h q) I)).trans (h1 _))

/-- The projection to a different degree is zero. -/
theorem complexProj_complexIncl_of_ne {p q : ℤ} (h : q ≠ p) (x : (ofDiagram (M.X p)).Total) :
    complexProj M q (complexIncl M p x) = 0 :=
  funext fun I => (congrArg _ (complexIncl_apply_of_ne h x I)).trans (zsmul_zero _)

/-- On the modules of degree `p`, with the signs of `complexIncl`, there is no sign. -/
theorem cochainTotal_complexIncl (z : HomComplex.Cochain M M' n) {p q : ℤ} (h : p + n = q) :
    cochainTotal z ∘ₗ complexIncl M p = complexIncl M' q ∘ₗ cochainMap (z.v p q h) := by
  refine LinearMap.ext fun x => ext_complexProj fun q' => ?_
  refine (complexProj_cochainTotal z (sub_add_cancel q' n) _).trans ?_
  by_cases hq : q' = q
  · subst hq
    obtain rfl : p = q' - n := by omega
    refine (congrArg _ (complexProj_complexIncl (M := M) (q' - n) x)).trans ?_
    exact (complexProj_complexIncl (M := M') q' _).symm
  · rw [complexProj_complexIncl_of_ne (by omega)]
    exact (map_zero _).trans (complexProj_complexIncl_of_ne hq _).symm

/-- The map of a cochain of degree `n` is a local map of degree `n`. -/
theorem cochainTotal_mem_localHom (z : HomComplex.Cochain M M' n) :
    cochainTotal z ∈ localHom (ofComplex M) (ofComplex M') n := by
  refine ⟨fun x J hx => funext fun q => ?_, fun d x hx => mem_piGrading_iff.2 fun J =>
    mem_prodGrading_iff.2 fun q hq => ?_⟩
  · refine (cochainTotal_apply z (sub_add_cancel q n) x J).trans ?_
    rw [hx J le_rfl]
    exact (congrArg _ (map_zero _)).trans (zsmul_zero _)
  · refine (cochainTotal_apply z (sub_add_cancel q n) x J).trans ?_
    have h1 := mem_prodGrading_iff.1 (mem_piGrading_iff.1 hx J) (q - n) (by omega)
    exact (congrArg _ ((congrArg _ h1).trans (map_zero _))).trans (zsmul_zero _)

private theorem cochainMap_v_d (z : Cocycle M M' n) {p q r s : ℤ} (hr : p + 1 = r) (hs : q + 1 = s)
    (h : p + n = q) (h' : r + n = s) (x : (ofDiagram (M.X p)).Total) :
    cochainMap (M'.d q s) (cochainMap (z.1.v p q h) x) =
      (n.negOnePow : ℤ) • cochainMap (z.1.v r s h') (cochainMap (M.d p r) x) := by
  have h1 := Cochain.congr_v (z.δ_eq_zero (n + 1)) p s (by omega)
  rw [δ_v n (n + 1) rfl _ _ _ _ q r (by omega) hr, Cochain.zero_v, Int.negOnePow_succ,
    Units.neg_smul, add_neg_eq_zero] at h1
  exact funext fun I => congrArg (fun φ : M.X p ⟶ M'.X s => φ.app I (x I)) h1

/-- **A cocycle between complexes of diagrams is a closed local map.** It maps the component at `I`
to the component at `I`, with the sign `(-1) ^ (n * dim I)`. For even `n` there is no sign. -/
noncomputable def ofCocycle (z : Cocycle M M' n) : closedHom (ofComplex M) (ofComplex M') n :=
  ⟨cochainTotal z.1, mem_closedHom_iff.2 ⟨cochainTotal_mem_localHom z.1, by
    refine LinearMap.ext fun x => ext_complexProj fun q => ?_
    have h1 := cochainMap_v_d z (show q - n - 1 + 1 = q - n by ring) (sub_add_cancel q 1)
      (show q - n - 1 + n = q - 1 by ring) (sub_add_cancel q n)
    have h2 := (complexProj_D (sub_add_cancel q 1) (cochainTotal z.1 x)).trans (congrArg₂ (· + ·)
      ((congrArg _ (complexProj_cochainTotal z.1 (show q - n - 1 + n = q - 1 by ring) x)).trans
        (h1 _)) (congrArg _ ((congrArg _
          (complexProj_cochainTotal z.1 (sub_add_cancel q n) x)).trans
            (LinearMap.congr_fun (cochainMap_comp_cobd (z.1.v (q - n) q _)) _).symm)))
    refine h2.trans (Eq.symm ?_)
    refine (map_zsmul (complexProj M' q) _ _).trans ?_
    refine (congrArg _ ((complexProj_cochainTotal z.1 (sub_add_cancel q n) _).trans
      ((congrArg _ (complexProj_D (sub_add_cancel (q - n) 1) x)).trans (map_add _ _ _)))).trans ?_
    refine (smul_add _ _ _).trans (congrArg (HAdd.hAdd _) ?_)
    exact (congrArg _ (map_zsmul (cochainMap (z.1.v (q - n) q _)) _ _)).trans
      (negOnePow_smul_smul ⟨0, by ring⟩ _)⟩⟩

variable [Finite S] [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)]

/-- **The class of this closed local map is the class of the cocycle.** -/
theorem homClass_ofCocycle (z : Cocycle M M' n) :
    (derivedObjectIso M).hom ≫ homClass (ofComplex M) (ofComplex M') n (ofCocycle z) =
      z.derivedClass ≫ (derivedObjectIso M').hom⟦n⟧' := by
  refine (Cocycle.derivedClass_precomp (resolutionι M) _).symm.trans
    (Eq.trans ?_ (Cocycle.derivedClass_postcomp z (resolutionι M')))
  refine congrArg Cocycle.derivedClass (Subtype.ext (Cochain.ext _ _ fun p q h => ?_))
  have h1 : (resolutionι M).f p ≫ (postCocycle _ _ n (ofCocycle z)).1.v p q h =
      z.1.v p q h ≫ (resolutionι M').f q := by
    ext L m
    refine Subtype.ext (Eq.trans ?_ (congrArg (fun ψ => complexIncl M' q ∘ₗ cochainMap ψ)
      (corepHom_comp m (z.1.v p q h))))
    exact congrArg (· ∘ₗ cochainMap (corepHom L m)) (cochainTotal_complexIncl z.1 h)
  simpa [Cocycle.postcomp, Cocycle.precomp] using h1

end Cocycle

/-! ### The class of a morphism from a diagram to a term of the complex -/

section FromDiagram

variable {S : Set (Finset ι)} [S.OrdConnected] {L : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ}
  {N : S ⥤ ModuleCat.{u} R} {n : ℤ}

private theorem bracket_complexIncl_comp (φ : N ⟶ L.X n) :
    bracket (ofDiagram N) (ofComplex L) n (complexIncl L n ∘ₗ cochainMap φ) =
      complexIncl L (n + 1) ∘ₗ cochainMap (φ ≫ L.d n (n + 1)) := by
  have h1 := (cochainMap_mem_closedHom φ).2
  refine (bracket_comp (zero_add n) (complexIncl L n) _).trans ?_
  rw [bracket_complexIncl rfl]
  refine (congrArg (_ + ·) ((congrArg (_ • ·) ((congrArg _ h1).trans
    (LinearMap.comp_zero _))).trans (smul_zero _))).trans (add_zero _)

/-- A morphism `φ` from a diagram `N` to the term `L.X n` of a complex of diagrams, with
`φ ≫ d = 0`, as a closed local map of degree `n`. On the component at `I` it is `φ` with the sign
`(-1) ^ (n * dim I)`. -/
noncomputable def ofFromDiagram (φ : N ⟶ L.X n) (hφ : φ ≫ L.d n (n + 1) = 0) :
    closedHom (ofDiagram N) (ofComplex L) n :=
  ⟨complexIncl L n ∘ₗ cochainMap φ,
    comp_mem_localHom (zero_add n) (complexIncl_mem n) (cochainMap_mem_closedHom φ).1,
    (bracket_complexIncl_comp φ).trans (hφ ▸ LinearMap.ext fun _ => map_zero (complexIncl L _))⟩

variable [Finite S] [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)]

variable (N) in
private theorem homClass_ofFromDiagram_single :
    homClass _ _ 0 (ofFromDiagram (L := (CochainComplex.singleFunctor _ 0).obj N)
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv (by simp)) =
        ShiftedHom.mk₀ 0 rfl ((derivedObjectDiagramIso N).inv ≫ (derivedObjectIso _).hom) := by
  refine (homClass_zero _).trans (congrArg _ ?_)
  rw [derivedObjectDiagramIso, Iso.trans_inv, Category.assoc]
  exact ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)).symm

/-- **The class of this closed local map is the class of the cocycle** `φ`. -/
theorem homClass_ofFromDiagram (φ : N ⟶ L.X n) (hφ : φ ≫ L.d n (n + 1) = 0) :
    (derivedObjectDiagramIso N).hom ≫ homClass _ _ n (ofFromDiagram φ hφ) =
      DerivedCategory.homClass φ hφ ≫ (derivedObjectIso L).hom⟦n⟧' := by
  let z := Cocycle.fromSingleMk φ (zero_add n) (n + 1) rfl hφ
  let j := ofFromDiagram (L := (CochainComplex.singleFunctor _ 0).obj N)
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv (by simp)
  have h1 : (ofFromDiagram φ hφ).1 = (ofCocycle z).1 ∘ₗ j.1 := by
    refine Eq.trans ?_
      (congrArg (· ∘ₗ cochainMap _) (cochainTotal_complexIncl z.1 (zero_add n))).symm
    refine LinearMap.ext fun x => congrArg (complexIncl L n) (funext fun I => ?_)
    refine congrArg (fun ψ : N ⟶ L.X n => ψ.app I (x I)) (show φ =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv ≫ z.1.v 0 n (zero_add n) from ?_)
    refine Eq.symm ((congrArg (_ ≫ ·) (Cochain.fromSingleMk_v φ (zero_add n))).trans ?_)
    exact Iso.inv_hom_id_assoc _ _
  have h2 := (congrArg (homClass _ _ n) (Subtype.ext h1)).trans
    (homClass_comp (add_zero n) (ofCocycle z) j)
  rw [homClass_ofFromDiagram_single, ShiftedHom.mk₀_comp, Category.assoc, homClass_ofCocycle] at h2
  exact (Iso.eq_inv_comp _).1 h2

end FromDiagram

/-! ### Closed and compatible families of elements -/

section Vertex

variable {K : PreAbstractSimplicialComplex ι} {L L' : CochainComplex (K.faces ⥤ ModuleCat.{u} R) ℤ}
  {n : ℤ}

/-- The families of elements `x J` of the modules of degree `n` of a complex of diagrams that are
closed and compatible with the maps of the diagrams. -/
def closedSections (L : CochainComplex (K.faces ⥤ ModuleCat.{u} R) ℤ) (n : ℤ) :
    Submodule R (∀ J, (L.X n).obj J) where
  carrier := {x | (∀ I J (h : I ≤ J), (L.X n).map (homOfLE h) (x I) = x J) ∧
    ∀ J, (L.d n (n + 1)).app J (x J) = 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun I J h => (map_add _ _ _).trans (congrArg₂ _ (h1 I J h) (h3 I J h)),
      fun J => (map_add _ _ _).trans ((congrArg₂ _ (h2 J) (h4 J)).trans (add_zero _))⟩
  zero_mem' := ⟨fun I J h => map_zero _, fun J => map_zero _⟩
  smul_mem' c x h := ⟨fun I J h' => (map_smul _ _ _).trans (congrArg _ (h.1 I J h')),
    fun J => (map_smul _ _ _).trans ((congrArg _ (h.2 J)).trans (smul_zero c))⟩

omit [LinearOrder ι] in
/-- **A closed section on an open set `U` that contains all sets `O J`** gives a closed and
compatible family, by restriction to the sets `O J`. -/
theorem res_mem_closedSections {k : Type u} [CommRing k] {B : TopCat.{u}}
    {O : K.faces ⥤ (Opens B)ᵒᵖ} {A : CochainComplex (ModuleSheaf k B) ℤ} {U : Opens B}
    (hU : ∀ J, (O.obj J).unop ≤ U) {n : ℤ} {s : (A.X n).obj.obj (op U)}
    (hs : s ∈ ModuleSheaf.closedSections A U n) : (fun J => (A.X n).res (hU J) s) ∈
      closedSections (((ModuleSheaf.sectionDiagram k O).mapHomologicalComplex (.up ℤ)).obj A) n :=
  ⟨fun I _ h => (A.X n).res_res (leOfHom (O.map (homOfLE h)).unop) (hU I) s,
    fun J => ModuleSheaf.res_mem_closedSections (hU J) hs⟩

/-- The morphism from the constant diagram that is given by a compatible family. -/
noncomputable def sectionHom (x : closedSections L n) : constDiagram R K ⟶ L.X n where
  app J := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (x.1 J))
  naturality I J h := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    refine (one_smul R _).trans (Eq.symm ?_)
    exact (congrArg _ (one_smul R _)).trans (x.2.1 I J (leOfHom h))

omit [LinearOrder ι] in
/-- The value at `1` is the given element. -/
theorem sectionHom_app_one (x : closedSections L n) (J : K.faces) :
    (sectionHom x).app J (1 : R) = x.1 J :=
  one_smul R _

omit [LinearOrder ι] in
/-- The composition with the differential is zero. -/
theorem sectionHom_comp_d (x : closedSections L n) : sectionHom x ≫ L.d n (n + 1) = 0 := by
  ext J
  exact (congrArg _ (one_smul R _)).trans (x.2.2 J)

/-- The element of the product of all modules with the components `x J` for the vertices `J`, and
zero for the other faces. -/
noncomputable def vertexElement (x : ∀ J, (L.X n).obj J) : (ofComplex L).Total := fun J =>
  if dim J.1 = 0 then (Pi.single (M := fun q => (L.X q).obj J) n (x J) : ∀ q, (L.X q).obj J) else 0

theorem vertexElement_apply_self (x : ∀ J, (L.X n).obj J) {J : K.faces} (h : dim J.1 = 0) :
    (vertexElement x J : ∀ q, (L.X q).obj J) n = x J :=
  (congrFun (ite_eq_left h) n).trans (Pi.single_eq_same (M := fun q => (L.X q).obj J) n (x J))

theorem vertexElement_apply_of_dim_ne (x : ∀ J, (L.X n).obj J) {J : K.faces} (h : dim J.1 ≠ 0) :
    vertexElement x J = 0 :=
  ite_eq_right h

theorem vertexElement_apply_of_ne (x : ∀ J, (L.X n).obj J) (J : K.faces) {q : ℤ} (h : q ≠ n) :
    (vertexElement x J : ∀ q, (L.X q).obj J) q = 0 := by
  by_cases hJ : dim J.1 = 0
  · exact (congrFun (ite_eq_left hJ) q).trans
      (Pi.single_eq_of_ne (M := fun q => (L.X q).obj J) h (x J))
  · exact congrFun (ite_eq_right hJ) q

/-- It is the value at the cochain `1` of the closed local map that is given by `x`. -/
theorem ofFromDiagram_oneCochain (x : closedSections L n) :
    (ofFromDiagram (sectionHom x) (sectionHom_comp_d x)).1 (oneCochain R K) =
      vertexElement x.1 := by
  refine funext fun J => funext fun q => ?_
  by_cases hq : q = n
  · subst hq
    refine (complexIncl_apply_self q _ J).trans ?_
    by_cases hJ : dim J.1 = 0
    · rw [hJ, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      refine ((congrArg ((sectionHom x).app J) (oneCochain_apply hJ)).trans
        (sectionHom_app_one x J)).trans (vertexElement_apply_self x.1 hJ).symm
    · refine (congrArg _ ((congrArg ((sectionHom x).app J) (oneCochain_apply_of_ne hJ)).trans
        (map_zero _))).trans ((zsmul_zero _).trans ?_)
      exact (congrFun (vertexElement_apply_of_dim_ne x.1 hJ) q).symm
  · exact (complexIncl_apply_of_ne hq _ J).trans (vertexElement_apply_of_ne x.1 J hq).symm

/-- **The element `vertexElement x` is closed**, of degree `n`. -/
theorem vertexElement_mem (x : closedSections L n) :
    vertexElement x.1 ∈ (ofComplex L).totalGrading n ⊓ ker (ofComplex L).D :=
  ofFromDiagram_oneCochain x ▸ one_mem_of_mem_closedHom (ofFromDiagram _ _).2

/-- A cocycle of degree `n` between complexes of diagrams maps `vertexElement x` to `vertexElement`
of the image of `x`. There is no sign. -/
theorem ofCocycle_vertexElement (z : Cocycle L L' n) {p q : ℤ} (h : p + n = q)
    (x : ∀ J, (L.X p).obj J) :
    (ofCocycle z).1 (vertexElement x) = vertexElement fun J => (z.1.v p q h).app J (x J) := by
  refine funext fun J => funext fun q' => ?_
  by_cases hq : q' = q
  · subst hq
    refine (cochainTotal_apply z.1 h _ J).trans ?_
    by_cases hJ : dim J.1 = 0
    · rw [hJ, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      exact (congrArg _ (vertexElement_apply_self x hJ)).trans
        (vertexElement_apply_self (fun J => (z.1.v p q' h).app J (x J)) hJ).symm
    · refine (congrArg _ ((congrArg _ (congrFun (vertexElement_apply_of_dim_ne x hJ) p)).trans
        (map_zero _))).trans ((zsmul_zero _).trans ?_)
      exact (congrFun (vertexElement_apply_of_dim_ne _ hJ) q').symm
  · refine (cochainTotal_apply z.1 (sub_add_cancel q' n) _ J).trans ?_
    refine (congrArg _ ((congrArg _ (vertexElement_apply_of_ne x J (by omega))).trans
      (map_zero _))).trans ((zsmul_zero _).trans ?_)
    exact (vertexElement_apply_of_ne _ J hq).symm

section Class

variable [Finite K.faces] [HasDerivedCategory.{v} (K.faces ⥤ ModuleCat.{u} R)]

/-- **The class of `vertexElement x`** is the class of the cocycle from the constant diagram that is
given by `x`. This is stated for the closed local map with the value `vertexElement x` at the
cochain `1`. -/
theorem constHomClass_ofFromDiagram (x : closedSections L n) :
    constHomClass L n (ofFromDiagram (sectionHom x) (sectionHom_comp_d x)) =
      DerivedCategory.homClass (sectionHom x) (sectionHom_comp_d x) := by
  rw [constHomClass_apply, ← Category.assoc, homClass_ofFromDiagram, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id]
  simp

/-- The same for the isomorphism between the cohomology of the total complex and the shifted
morphisms from the constant diagram. -/
theorem totalHomologyEquiv_vertexElement (a : ℤ) [L.IsStrictlyGE a]
    [∀ (q : ℤ) (J : K.faces), Injective ((L.X q).obj J)] (x : closedSections L n) :
    totalHomologyEquiv L a n (totalClass L n ⟨vertexElement x.1, vertexElement_mem x⟩) =
      DerivedCategory.homClass (sectionHom x) (sectionHom_comp_d x) := by
  rw [← constHomClass_ofFromDiagram, ← totalHomologyEquiv_class L a n]
  exact congrArg _ (congrArg _ (Subtype.ext (ofFromDiagram_oneCochain x).symm))

end Class

end Vertex

end FaceDiagram.LocalFamily

/-! ### Complexes of diagrams that represent models of complexes of sheaves -/

namespace ConicCover.LocalModel

open ModuleSheaf FaceDiagram FaceDiagram.LocalFamily

variable {ι : Type u} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} [Finite K.faces]
  {X : TopCat.{u}} {C : ConicCover K.faces X} {k : Type u} [CommRing k]
  [HasDerivedCategory.{w₁} (ModuleSheaf k X)] [HasDerivedCategory.{w₂} (K.faces ⥤ ModuleSheaf k X)]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} k)] [HasDerivedCategory.{w₄} (K.faces ⥤ ModuleCat.{u} k)]
  {F F' : DerivedCategory (ModuleSheaf k X)} (hF : C.isConicComplex k F)
  (hF' : C.isConicComplex k F') (M : C.Model F) (M' : C.Model F')
  {L L' : CochainComplex (K.faces ⥤ ModuleCat.{u} k) ℤ} (e : M.diagram ≅ Q.obj L)
  (e' : M'.diagram ≅ Q.obj L') (a b a' b' : ℤ) [L.IsStrictlyGE a] [L.IsStrictlyLE b]
  [L'.IsStrictlyGE a'] [L'.IsStrictlyLE b'] {n : ℤ}

/-- **Operators on the complexes of diagrams represent shifted morphisms.** Let `L` and `L'` be
complexes of diagrams that represent models of `F` and `F'`, by the isomorphisms `e` and `e'`. The
closed local map of a cocycle `z` from `L` to `L'` has as its class the shifted morphism from `F` to
`F'` that belongs to the class of `z` under `e` and `e'`. -/
theorem homEquiv_homMap_ofCocycle (z : Cocycle L L' n) :
    homEquiv hF hF' M M' n (homMap (ofCochainComplex hF M L e a b)
        (ofCochainComplex hF' M' L' e' a' b') n (ofCocycle z)) =
      e.hom ≫ z.derivedClass ≫ e'.inv⟦n⟧' := by
  refine (homEquiv_homMap (ofCochainComplex hF M L e a b) (ofCochainComplex hF' M' L' e' a' b') n
    (ofCocycle z)).trans ?_
  change (e.hom ≫ (derivedObjectIso L).hom) ≫ homClass _ _ n (ofCocycle z) ≫
    ((derivedObjectIso L').inv ≫ e'.inv)⟦n⟧' = _
  rw [Functor.map_comp, Category.assoc, reassoc_of% (homClass_ofCocycle z),
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The cohomology class of `vertexElement x`**, for a closed and compatible family `x` of
elements of `L`: it belongs to the class of the cocycle from the constant diagram to `L` that is
given by `x`. -/
theorem homEquiv_cohomologyMap_vertexElement (x : closedSections L n) :
    homEquiv (const C k).isConicComplex hF (const C k).model M n
        (cohomologyMap (ofCochainComplex hF M L e a b) n ⟨vertexElement x.1, vertexElement_mem x⟩) =
      DerivedCategory.homClass (sectionHom x) (sectionHom_comp_d x) ≫ e.inv⟦n⟧' := by
  let m := ofCochainComplex hF M L e a b
  let f : closedHom (ofDiagram (constDiagram k K)) m.family n :=
    ofFromDiagram (sectionHom x) (sectionHom_comp_d x)
  have h1 : cohomologyMap m n ⟨vertexElement x.1, vertexElement_mem x⟩ = homMap (const C k) m n f :=
    (congrArg _ (Subtype.ext (ofFromDiagram_oneCochain x).symm)).trans (cohomologyMap_one m n f)
  refine (congrArg _ h1).trans ((homEquiv_homMap (const C k) m n f).trans ?_)
  change (derivedObjectDiagramIso (constDiagram k K)).hom ≫
    homClass (ofDiagram (constDiagram k K)) _ n (ofFromDiagram _ _) ≫
      ((derivedObjectIso L).inv ≫ e.inv)⟦n⟧' = _
  rw [Functor.map_comp, reassoc_of% (homClass_ofFromDiagram (sectionHom x) (sectionHom_comp_d x)),
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end ConicCover.LocalModel
