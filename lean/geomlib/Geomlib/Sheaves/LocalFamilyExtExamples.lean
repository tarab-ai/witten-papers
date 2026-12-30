/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalFamilyMinimal
import Geomlib.Sheaves.LocalFamilyTotal
import Geomlib.Sheaves.LocalMapExamples
import Geomlib.Sheaves.TotalSingle

/-!
# Examples of shifted morphisms between diagrams

The simplicial complex is the boundary of a triangle, and the modules are vector spaces over `ℚ`.

* `FaceDiagram.Triangle.exists_endClass_ne_zero`: the constant diagram `ℚ` has a shifted
  endomorphism of degree `1` that is not zero and has the square zero.
* `MinimalModelExample.nonempty_derivedObject_family_iso`: the constant diagram `ℚ² → ℚ`,
  `(x, y) ↦ y`, as a family of graded modules has the object `ℚ` in the derived category.
* `MinimalModelExample.exists_homClass_family_ne_zero`: a shifted endomorphism of this family that
  is not zero, from an endomorphism of its minimal model.
* `MinimalModelExample.nonempty_shiftedHom_constComplex`: the shifted morphisms of degree `1` from
  the constant diagram `ℚ` to the constant diagram `ℚ² → ℚ`.
* `MinimalModelExample.exists_constHomClass_ne_zero`: a local map whose class is not zero.
* `MinimalModelExample.exists_minimalModel_constComplex`: the minimal model of this complex from the
  general theorem.
* `FaceDiagram.LocalFamily.homClass_corepMap_ne_zero`: the class of an inclusion of diagrams.
-/

open CategoryTheory LinearMap Finset

universe v u

/-! ### Morphisms of diagrams -/

namespace FaceDiagram.LocalFamily

/-- **Example** for `FaceDiagram.LocalFamily.homClass_cochainMap`: for `L ≤ J` the inclusion of the
diagram `corep R J` in `corep R L` has a class that is not zero. -/
theorem homClass_corepMap_ne_zero {ι : Type u} [LinearOrder ι] {S : Set (Finset ι)}
    [S.OrdConnected] [Finite S] {R : Type u} [CommRing R] [Nontrivial R]
    [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)] {L J : S} (h : L ≤ J) :
    homClass (ofDiagram (corep R J)) (ofDiagram (corep R L)) 0
      ⟨cochainMap (corepMap h), cochainMap_mem_closedHom _⟩ ≠ 0 := fun h0 => by
  rw [homClass_cochainMap, ← ShiftedHom.mk₀_zero _ _ 0 rfl] at h0
  have h1 := (ShiftedHom.homEquiv (0 : ℤ) rfl).injective h0
  rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero,
    Functor.map_eq_zero_iff] at h1
  have h2 : (corepOne h : (corep R L).obj J) = 0 :=
    congrArg (fun φ : corep R J ⟶ corep R L => φ.app J (corepOne le_rfl)) h1
  exact one_ne_zero (congrArg Subtype.val h2)

end FaceDiagram.LocalFamily

/-! ### The constant diagram on the boundary of a triangle -/

namespace FaceDiagram.Triangle

open LocalFamily

private theorem dim_le_one (J : boundary.faces) : dim J.1 ≤ 1 := by
  have h1 := (card_lt_iff_ne_univ J.1).2 J.2.2
  rw [Fintype.card_fin] at h1
  unfold dim
  omega

/-- The constant diagram is the diagram of `FaceDiagram.Triangle.diagram` for `t = 1`. -/
noncomputable def constIso : constDiagram ℚ boundary ≅ diagram 1 :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {I J} _ => by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : ℚ) => ?_)
    change x = weight 1 I J * x
    rw [weight, ite_self, one_mul]

/-- The cochain of degree `1` with the value `1` at one edge and `0` at the other two edges. -/
noncomputable def edgeCochain : Cochain (constDiagram ℚ boundary) :=
  fun J => if J = edge 2 then (1 : ℚ) else 0

theorem edgeCochain_mem : edgeCochain ∈ cochains (constDiagram ℚ boundary) 1 :=
  mem_cochains_iff.2 fun J hJ => ite_eq_right fun h => hJ (by rw [h]; decide)

theorem cobd_edgeCochain : cobd _ edgeCochain = 0 := by
  funext J
  refine mem_cochains_iff.1 (hasDegree_cobd 1 _ edgeCochain_mem) J fun h => ?_
  have := dim_le_one J
  omega

/-- This cochain is not a coboundary: the alternating sum of the values of a coboundary at the edges
is zero. -/
theorem cobd_ne_edgeCochain (y : Cochain (constDiagram ℚ boundary)) : cobd _ y ≠ edgeCochain := by
  intro hy
  let z : ∀ _ : boundary.faces, ℚ := cochainMap constIso.hom y
  have h (J : boundary.faces) : (cobd (diagram 1) z J : ℚ) = edgeCochain J :=
    (congrFun (LinearMap.congr_fun (cochainMap_comp_cobd constIso.hom) y) J).symm.trans
      (congrFun hy J)
  obtain ⟨h1, h2, h3⟩ := cobd_diagram (t := 1) z
  replace h1 : (1 : ℚ) = z (vertex 1) - z (vertex 0) := (h (edge 2)).symm.trans h1
  replace h2 : (0 : ℚ) = z (vertex 2) - 1 * z (vertex 0) :=
    ((h (edge 1)).trans (ite_eq_right (by decide))).symm.trans h2
  replace h3 : (0 : ℚ) = z (vertex 2) - z (vertex 1) :=
    ((h (edge 0)).trans (ite_eq_right (by decide))).symm.trans h3
  exact one_ne_zero (α := ℚ) (by linear_combination h1 - h2 + h3)

/-- **A closed local map that is not a boundary.** The constant diagram on the boundary of a
triangle has a closed local endomorphism `f` of degree `1` that is not a boundary. -/
theorem exists_notMem_boundaryHom :
    ∃ f : closedEnd (ofDiagram (constDiagram ℚ boundary)) 1, f.1 ∉ boundaryHom _ _ 1 := by
  obtain ⟨f, hf, h⟩ := exists_closedHom_one_eq (X := ofDiagram (constDiagram ℚ boundary))
    edgeCochain_mem cobd_edgeCochain
  refine ⟨⟨f, hf⟩, fun h1 => ?_⟩
  obtain ⟨y, -, hy⟩ := (mem_boundaryHom_iff_one hf).1 h1
  exact cobd_ne_edgeCochain y (hy.trans h)

/-- **The algebra of the shifted endomorphisms** of the constant diagram on the boundary of a
triangle has an element of degree `1` that is not zero and has the square zero. -/
theorem exists_endClass_ne_zero [HasDerivedCategory.{v} (boundary.faces ⥤ ModuleCat.{0} ℚ)] :
    ∃ f : closedEnd (ofDiagram (constDiagram ℚ boundary)) 1,
      endClass _ (DirectSum.of (closedEnd _ ·) 1 f) ≠ 0 ∧
        endClass _ (DirectSum.of (closedEnd _ ·) 1 f) ^ 2 = 0 := by
  obtain ⟨f, hf⟩ := exists_notMem_boundaryHom
  have (q : ℤ) (J : boundary.faces) : Injective
      ((((HomologicalComplex.single _ (.up ℤ) 0).obj (constDiagram ℚ boundary)).X q).obj J) :=
    injective_of_isSemisimpleRing _
  refine ⟨f, fun h => hf ?_, ?_⟩
  · rw [← endEquiv_mk 0 0 (homotopyEquivalent_ofDiagram (constDiagram ℚ boundary)),
      EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem] at h
    exact of_mem_boundaryIdeal_iff.1 h
  · -- there are no local maps of degree `2`
    have h1 : f.1 ∘ₗ f.1 = 0 := by
      have h2 := (comp_mem_closedHom (add_comm 1 1) f.2 f.2).1
      refine localMaps_ext (M := constDiagram ℚ boundary) (M' := constDiagram ℚ boundary)
        fun I m => funext fun J => ?_
      rw [localHom_ofDiagram] at h2
      refine h2 _ J fun I' _ hd => ?_
      have := dim_le_one J
      have h3 : 0 ≤ dim I'.1 := by
        have := I'.2.1.card_pos
        unfold dim
        omega
      omega
    rw [pow_two, ← map_mul, DirectSum.of_mul_of]
    exact (congrArg (fun z => endClass _ (DirectSum.of (closedEnd _ ·) _ z))
      (Subtype.ext h1)).trans ((congrArg _ (map_zero _)).trans (map_zero _))

end FaceDiagram.Triangle

/-! ### An explicit minimal model -/

namespace MinimalModelExample

open FaceDiagram FaceDiagram.LocalFamily

section Family

variable {ι : Type} [LinearOrder ι] (S : Set (Finset ι)) [Finite S] [S.OrdConnected]

omit [Finite S] in
/-- The constant diagram `ℚ² → ℚ`, `(x, y) ↦ y`, as a family of graded modules with a local
differential. -/
noncomputable def family : LocalFamily S ℚ where
  obj _ := (ℚ × ℚ) × ℚ
  grading _ := grading₀
  D := totalCobd (M S) (dM S)
  isLocal_D := isLocal_totalCobd _
  hasDegree_D := hasDegree_totalCobd_dM S
  D_mul_self := totalCobd_mul_self (dM_comp_dM S)

/-- The minimal model of this family is the constant diagram `ℚ`. The inclusion of the constant
diagram is `x ↦ ((x, 0), 0)`. -/
theorem exists_isHomotopyEquiv_family : ∃ π k, IsHomotopyEquiv (family S).D (ofDiagram (E S)).D π
    (LinearMap.diagonal fun _ => j₀) k 0 ∧ π ∈ localHom (family S) (ofDiagram (E S)) 0 ∧
      LinearMap.diagonal (fun _ => j₀) ∈ localHom (ofDiagram (E S)) (family S) 0 ∧
        k ∈ localHom (family S) (family S) (-1) := by
  have := Fintype.ofFinite S
  obtain ⟨π, k, h, ⟨h1, h2⟩, h3, h4, h5⟩ := exists_isContraction_constant S
  exact ⟨π, k, h.isHomotopyEquiv, ⟨h1, h3⟩, ⟨isLocal_diagonal _, h4⟩, ⟨h2, h5⟩⟩

/-- **Example** for `FaceDiagram.LocalFamily.HomotopyEquivalent.nonempty_iso`: the object of the
derived category of this family is the constant diagram `ℚ`, in degree zero. -/
theorem nonempty_derivedObject_family_iso [HasDerivedCategory.{v} (S ⥤ ModuleCat.{0} ℚ)] :
    Nonempty ((DerivedCategory.singleFunctor _ 0).obj (E S) ≅ (family S).derivedObject) := by
  obtain ⟨π, k, h, hπ, hj, hk⟩ := exists_isHomotopyEquiv_family S
  obtain ⟨e⟩ := HomotopyEquivalent.nonempty_iso ⟨π, hπ, _, hj, k, hk, 0, Submodule.zero_mem _, h⟩
  exact ⟨derivedObjectDiagramIso (E S) ≪≫ e.symm⟩

end Family

/-- **Example** for `FaceDiagram.LocalFamily.congr_homClass`: on the boundary of a triangle let `f`
be a closed local endomorphism of degree `1` of the constant diagram `ℚ` that is not a boundary. The
endomorphism `j f π` of the constant diagram `ℚ² → ℚ`, where `π` and `j` are the maps to the minimal
model and back, corresponds to `f`; so its class is not zero. -/
theorem exists_homClass_family_ne_zero
    [HasDerivedCategory.{v} (Triangle.boundary.faces ⥤ ModuleCat.{0} ℚ)] :
    ∃ e : closedHom (family Triangle.boundary.faces) (family Triangle.boundary.faces) 1,
      homClass _ _ 1 e ≠ 0 := by
  obtain ⟨π, k, h, hπ, hj, hk⟩ := exists_isHomotopyEquiv_family Triangle.boundary.faces
  obtain ⟨f, hf, -⟩ := Triangle.exists_endClass_ne_zero
  by_contra! h0
  have h1 := congr_homClass h hπ hj hk (Submodule.zero_mem _) f
  rw [h0, map_zero, map_zero] at h1
  exact hf ((endClass_of f).trans h1.symm)

/-! ### A complex of diagrams with two terms -/

section Complex

/-- The constant diagram `ℚ² → ℚ`, `(x, y) ↦ y`, on the boundary of a triangle, as a complex of
diagrams in the degrees `0` and `1`. -/
noncomputable def constComplex : CochainComplex (Triangle.boundary.faces ⥤ ModuleCat.{0} ℚ) ℤ :=
  ((Functor.const Triangle.boundary.faces).mapHomologicalComplex (.up ℤ)).obj complex₀

theorem subsingleton_complex₀_X {q : ℤ} (h : q ≠ 0) (h' : q ≠ 1) : Subsingleton (complex₀.X q) :=
  ⟨fun x y => Subtype.ext (((Prod.ext ((mem_grading₀_iff.1 x.2).1 h)
    ((mem_grading₀_iff.1 x.2).2 h') : x.1 = 0)).trans
      (Prod.ext ((mem_grading₀_iff.1 y.2).1 h) ((mem_grading₀_iff.1 y.2).2 h') : y.1 = 0).symm)⟩

instance : constComplex.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).2 fun q hq =>
  Functor.isZero _ fun _ =>
    @ModuleCat.isZero_of_subsingleton _ _ _ (subsingleton_complex₀_X (by omega) (by omega))

instance : constComplex.IsStrictlyLE 1 := (CochainComplex.isStrictlyLE_iff _ _).2 fun q hq =>
  Functor.isZero _ fun _ =>
    @ModuleCat.isZero_of_subsingleton _ _ _ (subsingleton_complex₀_X (by omega) (by omega))

theorem asFunctor_constComplex :
    constComplex.asFunctor = (Functor.const Triangle.boundary.faces).obj complex₀ :=
  rfl

instance (q : ℤ) (J : Triangle.boundary.faces) : Injective ((constComplex.X q).obj J) :=
  injective_of_isSemisimpleRing _

private theorem nonempty_complex₁_iso : Nonempty
    (complex₁ ≅ (HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) 0).obj (.of ℚ ℚ)) := by
  have h (q : ℤ) (hq : q ≠ 0) : Limits.IsZero (complex₁.X q) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun x y => Subtype.ext
      ((mem_concentrated_iff.1 x.2 hq).trans (mem_concentrated_iff.1 y.2 hq).symm)⟩
  have : CochainComplex.IsStrictlyGE complex₁ 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun q hq => h q hq.ne
  have : CochainComplex.IsStrictlyLE complex₁ 0 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun q hq => h q hq.ne'
  obtain ⟨A, ⟨e⟩⟩ := CochainComplex.exists_iso_single complex₁ 0
  let e₀ : A ≅ .of ℚ ℚ := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).symm ≪≫
    HomologicalComplex.Hom.isoApp e.symm 0 ≪≫ LinearEquiv.toModuleIso
      ((LinearEquiv.ofEq (concentrated ℚ ℚ 0) ⊤ (ite_eq_left rfl)).trans Submodule.topEquiv)
  exact ⟨e ≪≫ (HomologicalComplex.single _ _ 0).mapIso e₀⟩

/-- The cohomology of the total complex of the constant diagram `ℚ² → ℚ` in degree `1` is `ℚ`. -/
theorem nonempty_homology_total_constComplex :
    Nonempty ((totalFunctor.obj constComplex.asFunctor).homology 1 ≃ₗ[ℚ] ℚ) := by
  have := quasiIso_totalFunctor_map_const Triangle.boundary.faces
  obtain ⟨e⟩ := nonempty_complex₁_iso
  let e₁ : (Functor.const Triangle.boundary.faces).obj complex₁ ≅
      Triangle.diagram 1 ⋙ HomologicalComplex.single _ (.up ℤ) 0 :=
    (Functor.const _).mapIso e ≪≫ (Functor.constComp _ _ _).symm ≪≫
      Functor.isoWhiskerRight Triangle.constIso _
  let e₂ : (totalFunctor.obj ((Functor.const Triangle.boundary.faces).obj complex₁)).homology 1 ≅
      (totalFunctor.obj ((Functor.const Triangle.boundary.faces).obj complex₀)).homology 1 :=
    asIso (HomologicalComplex.homologyMap
      (totalFunctor.map ((Functor.const Triangle.boundary.faces).map ι₀)) 1)
  exact Triangle.homology_one_total.map fun e₃ => (e₂.symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ 1).mapIso (totalFunctor.mapIso e₁)).toLinearEquiv ≪≫ₗ e₃

variable [HasDerivedCategory.{v} (Triangle.boundary.faces ⥤ ModuleCat.{0} ℚ)]

/-- **Example** for `FaceDiagram.LocalFamily.totalHomologyEquiv`: the shifted morphisms of degree
`1` from the constant diagram `ℚ` to this complex are a vector space of dimension `1`. -/
theorem nonempty_shiftedHom_constComplex :
    Nonempty (ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj
      (constDiagram ℚ Triangle.boundary)) (DerivedCategory.Q.obj constComplex) (1 : ℤ) ≃ₗ[ℚ] ℚ) :=
  nonempty_homology_total_constComplex.map fun e => (totalHomologyEquiv constComplex 0 1).symm ≪≫ₗ e

/-- **Example** for `FaceDiagram.LocalFamily.totalHomologyEquiv_class`: a closed local map from the
constant diagram `ℚ` to this complex whose class is not zero. Its value at the cochain `1` is a
cycle of the total complex that is not a boundary. -/
theorem exists_constHomClass_ne_zero :
    ∃ f : closedHom (ofDiagram (constDiagram ℚ Triangle.boundary)) (ofComplex constComplex) 1,
      constHomClass constComplex 1 f ≠ 0 := by
  obtain ⟨e⟩ := nonempty_homology_total_constComplex
  obtain ⟨y, hy⟩ := totalClass_surjective constComplex 1 (e.symm 1)
  obtain ⟨f, hf, h⟩ := exists_closedHom_one_eq (X := ofComplex constComplex) y.2.1 y.2.2
  refine ⟨⟨f, hf⟩, fun h0 => ?_⟩
  have h1 := (totalHomologyEquiv_class constComplex 0 1 ⟨f, hf⟩).trans h0
  rw [LinearEquiv.map_eq_zero_iff] at h1
  have h2 : e.symm 1 = 0 := hy.symm.trans ((congrArg _ (Subtype.ext h.symm)).trans h1)
  exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h2)

/-- **Example** for `FaceDiagram.LocalFamily.exists_minimalModel_algEquiv`: a minimal model of this
complex has modules that are concentrated in degree `0`, since `ℚ² → ℚ` is surjective. The
cohomology algebra of its local endomorphisms are the shifted endomorphisms of the complex. -/
theorem exists_minimalModel_constComplex :
    ∃ X : LocalFamily Triangle.boundary.faces ℚ, IsStrictlyLocal X.D ∧
      (∀ I, X.grading I 0 = ⊤ ∧ ∀ n ≠ 0, X.grading I n = ⊥) ∧
        Nonempty (EndCohomology X ≃ₐ[ℚ] ShiftedEnd (DerivedCategory.Q.obj constComplex)) := by
  obtain ⟨X, h1, h2, h3, h4⟩ := exists_minimalModel_algEquiv constComplex 0 1
  have h5 (I) (n : ℤ) (hn : n ≠ 0) : X.grading I n = ⊥ := by
    have h6 : Subsingleton (complex₀.homology n) := by
      by_cases hn' : n = 1
      · subst hn'
        exact subsingleton_homology_one
      · have := subsingleton_complex₀_X hn hn'
        exact ModuleCat.subsingleton_of_isZero (HomologicalComplex.ExactAt.of_isZero
          (ModuleCat.isZero_of_subsingleton (complex₀.X n))).isZero_homology
    obtain ⟨e⟩ := h3 I n
    exact Submodule.subsingleton_iff_eq_bot.1
      (e.injective.subsingleton (β := complex₀.homology n))
  refine ⟨X, h1, fun I => ⟨?_, h5 I⟩, h4⟩
  rw [← (h2 I).submodule_iSup_eq_top]
  refine le_antisymm (le_iSup _ 0) (iSup_le fun n => ?_)
  by_cases hn : n = 0
  · rw [hn]
  · rw [h5 I n hn]
    exact bot_le

end Complex

end MinimalModelExample
