/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCoverCircleExamples
import Geomlib.Sheaves.ConicCoverExamples
import Geomlib.Sheaves.ConicLocalModel
import Geomlib.Sheaves.LocalFamilyExtExamples

/-!
# Examples of local models of conic complexes

* `ConicCover.exists_nonempty_homology_total_equiv`: over a field the cohomology of a conic complex
  is the cohomology of the total complex of a bounded complex of diagrams.
* `ConicCover.Halves.exists_comp_ne_zero_and_stalk_eq_zero`: a shifted morphism that acts on the
  cohomology and is zero on the cohomology of the stalks. It is the extension of the sheaf `k` at
  the point `0` of `[0, 1]` by the sheaf that is `k` on `(0, 1)`. The local map has only one
  component that is not zero, from the vertex `0` of the nerve to the edge.
* `ConicCover.Circle.exists_shiftedEnd_constQ`: an element of degree `1` with the square zero in the
  algebra of the shifted endomorphisms of the constant sheaf on the circle.
-/

open CategoryTheory Abelian DerivedCategory TopologicalSpace Finset

universe w₁ w₂ w₃ w₄ u

/-! ### The cohomology of a conic complex over a field -/

/-- **Example** for `ConicCover.totalHomologyEquiv`. Over a field the cohomology of every conic
complex is the cohomology of the total complex of a bounded complex of diagrams. -/
theorem ConicCover.exists_nonempty_homology_total_equiv {ι : Type u} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} [Finite K.faces] {X : TopCat.{u}}
    {C : ConicCover K.faces X} {k : Type u} [Field k] [HasDerivedCategory.{w₁} (ModuleSheaf k X)]
    {F : DerivedCategory (ModuleSheaf k X)} (hF : C.isConicComplex k F) :
    ∃ L : CochainComplex (K.faces ⥤ ModuleCat.{u} k) ℤ,
      (∃ a b, L.IsStrictlyGE a ∧ L.IsStrictlyLE b) ∧
        ∀ n, Nonempty ((FaceDiagram.totalFunctor.obj L.asFunctor).homology n ≃ₗ[k] ShiftedHom
          ((singleFunctor (ModuleSheaf k X) 0).obj ((ModuleSheaf.const k X).obj (.of k k)))
            F n) := by
  let := HasDerivedCategory.standard (K.faces ⥤ ModuleSheaf k X)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  let := HasDerivedCategory.standard (K.faces ⥤ ModuleCat.{u} k)
  obtain ⟨M⟩ := nonempty_model hF
  obtain ⟨L, a, b, ha, hb, ⟨e⟩⟩ := M.exists_cochainComplex hF.1
  have (q : ℤ) (J : K.faces) : Injective ((L.X q).obj J) :=
    FaceDiagram.injective_of_isSemisimpleRing _
  exact ⟨L, ⟨a, b, ha, hb⟩, fun n => ⟨totalHomologyEquiv hF M L e a n⟩⟩

/-! ### An extension that is zero on the stalks -/

namespace ConicCover.Halves

open FaceDiagram FaceDiagram.LocalFamily ModuleSheaf ModuleSheaf.Interval

variable {k : Type} [Field k]

private theorem cobd_pointDiagram (L : (nerve halfSet).faces) : cobd (pointDiagram k L) = 0 := by
  refine LinearMap.ext fun x => funext fun J => ?_
  by_cases hJ : J = L
  · subst hJ
    exact isStrictlyLocal_cobd x J fun I hI => pointDiagram_eq_zero hI.ne _
  · exact pointDiagram_eq_zero hJ _

private theorem D_pointDiagram (L : (nerve halfSet).faces) :
    (ofDiagram (pointDiagram k L)).D = 0 := cobd_pointDiagram L

/-- The local map of degree `1` from the diagram with the value `k` at the vertex `0` to the diagram
with the value `k` at the edge. -/
theorem pointMap_mem_closedHom : pointMap k left edge ∈
    closedHom (ofDiagram (pointDiagram k left)) (ofDiagram (pointDiagram k edge)) 1 := by
  refine ⟨?_, LinearMap.ext fun x => ?_⟩
  · rw [localHom_ofDiagram]
    exact pointMap_mem (show ({0} : Finset (Fin 2)) ⊆ {0, 1} by decide) (by decide)
  · have h1 := (congrArg (pointMap k left edge)
      (LinearMap.congr_fun (cobd_pointDiagram left) x)).trans (map_zero _)
    have h2 := LinearMap.congr_fun (cobd_pointDiagram edge) (pointMap k left edge x)
    refine (bracket_apply _ x).trans ((congrArg₂ (fun a b : (ofDiagram (pointDiagram k edge)).Total
      => a - ((1 : ℤ).negOnePow : ℤ) • b) h2 h1).trans ?_)
    exact (congrArg _ (smul_zero _)).trans (sub_zero _)

/-- **Example** for `ConicCover.LocalModel.cohomologyMap_apply` and
`ConicCover.LocalModel.shiftMap_stalkEquiv`. Let `k_0` be the sheaf that is `k` at the point `0` of
`[0, 1]`, and `k_U` the sheaf that is `k` on `U = (0, 1)`. There is a shifted morphism `α` of degree
`1` from `k_0` to `k_U` that maps a cohomology class of degree `0` to a class of degree `1` that is
not zero, but `α` is zero on the cohomology of the stalks at the vertices. It is the class of the
local map from the vertex `0` of the nerve to the edge. -/
theorem exists_comp_ne_zero_and_stalk_eq_zero [HasDerivedCategory.{w₁} (ModuleSheaf k I)]
    [HasDerivedCategory.{w₃} (ModuleCat.{0} k)] :
    ∃ α : ShiftedHom
        ((singleFunctor (ModuleSheaf k I) 0).obj ((restrictClosed k (pt 0)).obj (kI k)))
        ((singleFunctor (ModuleSheaf k I) 0).obj (openInterval k)) 1,
      (∃ x : ShiftedHom ((singleFunctor (ModuleSheaf k I) 0).obj (kI k)) _ 0,
        x.comp α (add_zero 1) ≠ 0) ∧
      ∀ J (q q' : ℤ) (h : 1 + q = q'), (homologyFunctor (ModuleCat.{0} k) 0).shiftMap
        (α.map (stalk k (cover.cone J).vertex).mapDerivedCategory) q q' h = 0 := by
  let := HasDerivedCategory.standard ((nerve halfSet).faces ⥤ ModuleSheaf k I)
  let := HasDerivedCategory.standard ((nerve halfSet).faces ⥤ ModuleCat.{0} k)
  obtain ⟨⟨_, ε, hε⟩, rfl⟩ := exists_model_point (k := k)
  obtain ⟨⟨_, ε', hε'⟩, rfl⟩ := exists_model_openInterval (k := k)
  let m := LocalModel.ofSheafModel isConic_point ⟨_, ε, hε⟩
  let m' := LocalModel.ofSheafModel isConic_openInterval ⟨_, ε', hε'⟩
  let g : closedHom m.family m'.family 1 := ⟨pointMap k left edge, pointMap_mem_closedHom⟩
  let x : m.family.Total := Pi.single left (pointOne k left)
  have hx : x ∈ m.family.totalGrading 0 ⊓ LinearMap.ker m.family.D := by
    refine ⟨mem_cochains_iff.2 fun J hJ => ?_, LinearMap.congr_fun (D_pointDiagram left) x⟩
    exact pointDiagram_eq_zero (fun h => hJ (by rw [h]; decide)) _
  have hgx : g.1 x ∈ m'.family.totalGrading 1 ⊓ LinearMap.ker m'.family.D := by
    refine ⟨mem_cochains_iff.2 fun J hJ => ?_, LinearMap.congr_fun (D_pointDiagram edge) (g.1 x)⟩
    exact pointDiagram_eq_zero (fun h => hJ (by rw [h]; decide)) _
  refine ⟨m.homMap m' 1 g, ⟨m.cohomologyMap 0 ⟨x, hx⟩, fun h => ?_⟩, fun J q q' h => ?_⟩
  · have h1 := (LocalModel.cohomologyMap_apply m m' (add_zero 1) g ⟨x, hx⟩ hgx).trans h
    obtain ⟨y, -, hy⟩ := LocalModel.cohomologyMap_eq_zero_iff.1 h1
    have h2 : g.1 x = 0 := hy.symm.trans (LinearMap.congr_fun (D_pointDiagram edge) y)
    have h3 : pointMapCoeff (pointMap k left edge) = 0 :=
      (congrArg (fun z : Cochain (pointDiagram k edge) => pointCoeff k edge (z edge)) h2).trans
        (map_zero _)
    exact one_ne_zero (pointMapCoeff_pointMap.symm.trans h3)
  · refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := (m.stalkEquiv isStrictlyLocal_cobd J q).surjective z
    refine (LocalModel.shiftMap_stalkEquiv m m' isStrictlyLocal_cobd isStrictlyLocal_cobd g J h
      z).trans ?_
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
    by_cases hJ : J = edge
    · subst hJ
      have h1 : (Pi.single edge z.1 : Cochain (pointDiagram k left)) left = 0 :=
        Pi.single_eq_of_ne (by decide) _
      have h2 : pointMap k left edge (Pi.single edge z.1) = 0 := by
        rw [pointMap_apply, h1, map_zero, zero_smul, Pi.single_zero]
      exact congrFun h2 edge
    · exact pointDiagram_eq_zero hJ _

end ConicCover.Halves

/-! ### The cohomology algebra of the circle -/

namespace ConicCover.Circle

open FaceDiagram FaceDiagram.LocalFamily

/-- **Example** for `ConicCover.LocalModel.endEquiv`. The algebra of the shifted endomorphisms of
the constant sheaf `ℚ` on the circle has an element of degree `1` that is not zero and has the
square zero. -/
theorem exists_shiftedEnd_constQ [HasDerivedCategory.{w₁} (ModuleSheaf ℚ T)] :
    ∃ α : ShiftedHom ((singleFunctor (ModuleSheaf ℚ T) 0).obj constQ)
      ((singleFunctor (ModuleSheaf ℚ T) 0).obj constQ) 1,
        ShiftedEnd.of α ≠ 0 ∧ ShiftedEnd.of α ^ 2 = 0 := by
  let := HasDerivedCategory.standard (Triangle.boundary.faces ⥤ ModuleSheaf ℚ T)
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let := HasDerivedCategory.standard (Triangle.boundary.faces ⥤ ModuleCat.{0} ℚ)
  let m := LocalModel.const triangleCover ℚ
  obtain ⟨f, h1, h2⟩ := Triangle.exists_endClass_ne_zero
  have h3 := LocalModel.endEquiv_mk_of m 1 f
  refine ⟨m.homMap m 1 f, ?_, ?_⟩
  · rw [← h3, Ne, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
    exact fun h => h1 (endClass_eq_zero h)
  · have (q : ℤ) (J : Triangle.boundary.faces) : Injective ((((HomologicalComplex.single _ (.up ℤ)
        0).obj (constDiagram ℚ Triangle.boundary)).X q).obj J) := injective_of_isSemisimpleRing _
    rw [← h3, ← map_pow, ← map_pow, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
    exact (endClass_eq_zero_iff 0 0 (homotopyEquivalent_ofDiagram
      (constDiagram ℚ Triangle.boundary))).1 ((map_pow _ _ _).trans h2)

end ConicCover.Circle
