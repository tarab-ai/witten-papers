/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalExtExamples
import Geomlib.Sheaves.LocalFamilyExtension

/-!
# The class of a local map, examples

Examples for `Geomlib.Sheaves.LocalFamilyClass` and `Geomlib.Sheaves.LocalFamilyExtension`.

* If `S` has only the two elements `L < J`, `L = J \ {i}`, the diagram with the value `k` at both is
  an extension of the diagram with the value `k` at `L` by the diagram with the value `k` at `J`.
  Its class is the local map with the coefficient `(-1) ^ pos i J`. For the edge `{0, 1}` this is
  `-1` for the vertex `0` and `1` for the vertex `1`.
* If the gradings do not span the modules, a closed local map that is not zero can have the class
  zero.

## Main results

* `FaceDiagram.LocalFamily.homClass_pointMap`: the class of the extension on two sets.
* `FaceDiagram.LocalFamily.isZero_derivedObject_ungraded`: a family that is not zero, but has the
  object zero in the derived category.
-/

open CategoryTheory LinearMap Finset

universe v u

namespace FaceDiagram.LocalFamily

/-! ### The extension on two sets -/

section Interval

variable {ι : Type u} [LinearOrder ι] {k : Type u} [Field k] {S : Set (Finset ι)}
  [S.OrdConnected] {L J : S}

omit [S.OrdConnected] in
private theorem cobd_apply_left (h : L < J) (hS : ∀ I, I = L ∨ I = J) {N : S ⥤ ModuleCat.{u} k}
    (x : Cochain N) : cobd N x L = 0 := by
  rw [cobd_apply]
  refine sum_eq_zero fun i hi => ?_
  have h1 : L.1.erase i ∉ S := fun h2 => by
    have h3 : (⟨_, h2⟩ : S) < L := erase_ssubset hi
    rcases hS ⟨_, h2⟩ with h4 | h4
    · exact h3.ne h4
    · exact (h3.trans h).ne h4
  rw [res_eq_zero L h1, LinearMap.zero_apply, smul_zero]

omit [S.OrdConnected] in
private theorem cobd_apply_right (h : L < J) (hS : ∀ I, I = L ∨ I = J) {i : ι} (hi : i ∈ J.1)
    (hJ : J.1.erase i = L.1) {N : S ⥤ ModuleCat.{u} k} (x : Cochain N) :
    cobd N x J = (-1 : ℤ) ^ pos i J.1 • N.map (homOfLE h.le) (x L) := by
  rw [cobd_apply, sum_eq_single_of_mem i hi fun j hj hij => ?_, hJ, res_apply h.le]
  have h1 : J.1.erase j ∉ S := fun h2 => by
    rcases hS ⟨_, h2⟩ with h4 | h4
    · have h5 : i ∉ J.1.erase j := by
        rw [show J.1.erase j = J.1.erase i from (congrArg Subtype.val h4).trans hJ.symm]
        exact notMem_erase i _
      exact h5 (mem_erase.2 ⟨hij.symm, hi⟩)
    · exact (erase_ssubset hj).ne (congrArg Subtype.val h4)
  rw [res_eq_zero J h1, LinearMap.zero_apply, smul_zero]

/-- The map of degree `1` from the diagram with the value `k` at `L` to the diagram with the value
`k` at `J` is closed. -/
theorem pointMap_mem_closedHom (h : L < J) (hS : ∀ I, I = L ∨ I = J)
    (hd : dim J.1 = dim L.1 + 1) :
    pointMap k L J ∈ closedHom (ofDiagram (pointDiagram k L)) (ofDiagram (pointDiagram k J)) 1 := by
  have := Finite.of_injective (fun I : S => decide (I = L)) fun I I' hI => by
    have h1 : I = L ↔ I' = L := decide_eq_decide.1 hI
    rcases hS I with rfl | rfl
    · exact (h1.1 rfl).symm
    · exact ((hS I').resolve_left fun h2 => h.ne' (h1.2 h2)).symm
  refine mem_closedHom_iff.2 ⟨?_, LinearMap.ext fun (x : Cochain (pointDiagram k L)) => ?_⟩
  · rw [localHom_ofDiagram]
    exact pointMap_mem h.le hd
  · have h1 : pointMap k L J (cobd _ x) = 0 := by
      rw [pointMap_apply, cobd_apply_left h hS, map_zero, zero_smul, Pi.single_zero]
    have h2 : cobd _ (pointMap k L J x) = 0 := funext fun I => by
      rcases hS I with rfl | rfl
      · exact cobd_apply_left h hS _
      · exact isStrictlyLocal_cobd _ I fun I' hI' => pointDiagram_eq_zero hI'.ne _
    exact h2.trans ((congrArg _ h1).trans (zsmul_zero _)).symm

/-- The section `1 ↦ 1` of `corep k L ⟶ pointDiagram k L`. -/
private noncomputable def intervalSection (L : S) :
    (ofDiagram (pointDiagram k L)).Total →ₗ[k] (ofDiagram (corep k L)).Total := by
  classical
  exact LinearMap.single k (fun I => (corep k L).obj I) L ∘ₗ
    LinearMap.toSpanSingleton k _ (corepOne le_rfl) ∘ₗ pointCoeff k L ∘ₗ
      LinearMap.proj (φ := fun I => (pointDiagram k L).obj I) L

private theorem intervalSection_self (x : (ofDiagram (pointDiagram k L)).Total) :
    intervalSection L x L = pointCoeff k L (x L) • corepOne le_rfl := by
  classical
  exact Pi.single_eq_same _ _

private theorem intervalSection_of_ne {I : S} (hI : I ≠ L)
    (x : (ofDiagram (pointDiagram k L)).Total) : intervalSection L x I = 0 := by
  classical
  exact Pi.single_eq_of_ne hI _

private theorem intervalSection_mem (L : S) : intervalSection (k := k) L ∈
    localHom (ofDiagram (pointDiagram k L)) (ofDiagram (corep k L)) 0 := by
  have h1 (x : (ofDiagram (pointDiagram k L)).Total) (hx : x L = 0) (I : S) :
      intervalSection L x I = 0 := by
    by_cases hIL : I = L
    · subst hIL
      rw [intervalSection_self, hx]
      exact (congrArg (· • _) (map_zero _)).trans (zero_smul k _)
    · exact intervalSection_of_ne hIL x
  refine ⟨fun x I hx => ?_, fun n x hx => mem_cochains_iff.2 fun I hI => ?_⟩ <;>
    by_cases hIL : I = L
  · exact h1 x (hIL ▸ hx I le_rfl) I
  · exact intervalSection_of_ne hIL x
  · subst hIL
    exact h1 x (mem_cochains_iff.1 hx I (by omega)) I
  · exact intervalSection_of_ne hIL x

private theorem cochainMap_comp_intervalSection (L : S) :
    cochainMap (corepHom L (pointOne k L)) ∘ₗ intervalSection L = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun I => ?_
  by_cases hIL : I = L
  · subst hIL
    refine (congrArg ((corepHom I (pointOne k I)).app I) (intervalSection_self x)).trans ?_
    refine (map_smul ((corepHom I (pointOne k I)).app I).hom _ _).trans ?_
    refine (congrArg (_ • ·) (corepHom_app_self (pointOne k I))).trans ?_
    exact pointCoeff_smul_pointOne (x I)
  · exact (pointDiagram_eq_zero hIL _).trans (pointDiagram_eq_zero hIL _).symm

private theorem bracket_intervalSection (h : L < J) (hS : ∀ I, I = L ∨ I = J) {i : ι} (hi : i ∈ J.1)
    (hJ : J.1.erase i = L.1) (x : Cochain (pointDiagram k L)) (I : S) :
    bracket (ofDiagram (pointDiagram k L)) (ofDiagram (corep k L)) 0 (intervalSection L) x I =
      if hI : I = J then (-1 : ℤ) ^ pos i J.1 • pointCoeff k L (x L) • corepOne (hI ▸ h.le)
      else 0 := by
  have h1 : intervalSection L (cobd _ x) I = 0 := by
    rcases hS I with rfl | rfl
    · refine (intervalSection_self (cobd _ x)).trans ?_
      refine (congrArg (pointCoeff k I · • _) (cobd_apply_left h hS x)).trans ?_
      exact (congrArg (· • _) (map_zero _)).trans (zero_smul k _)
    · exact intervalSection_of_ne h.ne' _
  have h2 : bracket (ofDiagram (pointDiagram k L)) (ofDiagram (corep k L)) 0 (intervalSection L) x
      I = cobd (corep k L) (intervalSection L x) I := by
    refine sub_eq_self.2 ?_
    exact (congrArg _ h1).trans (zsmul_zero _)
  rw [h2]
  rcases hS I with rfl | rfl
  · rw [dite_eq_right h.ne]
    exact cobd_apply_left h hS _
  · rw [dite_eq_left rfl]
    refine (cobd_apply_right h hS hi hJ _).trans (congrArg _ ?_)
    refine (congrArg _ (intervalSection_self x)).trans ?_
    exact map_smul ((corep k L).map (homOfLE h.le)).hom _ _

/-- **The sign of the class of an extension.** Let `L < J` be the only elements of `S`, and
`L = J \ {i}`. The diagram with the value `k` at `L` and at `J` is an extension of the diagram with
the value `k` at `L` by the diagram with the value `k` at `J`. Its class is `(-1) ^ pos i J`, the
sign of `i` in the coboundary. -/
theorem homClass_pointMap [Finite S] [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} k)] (h : L < J)
    (hS : ∀ I, I = L ∨ I = J) {i : ι} (hi : i ∈ J.1) (hJ : J.1.erase i = L.1)
    (hd : dim J.1 = dim L.1 + 1) :
    (derivedObjectDiagramIso (pointDiagram k L)).hom ≫ homClass _ _ 1
      ((-1 : ℤ) ^ pos i J.1 • ⟨pointMap k L J, pointMap_mem_closedHom h hS hd⟩) =
      (shortExact_intervalSequence (k := k) h hS).singleδ ≫
        (derivedObjectDiagramIso (pointDiagram k J)).hom⟦(1 : ℤ)⟧' := by
  refine homClass_eq_singleδ (shortExact_intervalSequence (k := k) h hS)
    (s := intervalSection L) (intervalSection_mem L)
      (cochainMap_comp_intervalSection L) _ ?_
  refine LinearMap.ext fun (x : Cochain (pointDiagram k L)) => funext fun I => ?_
  refine Eq.trans ?_ (bracket_intervalSection h hS hi hJ x I).symm
  rcases hS I with rfl | rfl
  · rw [dite_eq_right h.ne]
    exact (congrArg ((intervalSequence (k := k) h hS).f.app I) (pointDiagram_eq_zero h.ne _)).trans
      (map_zero ((intervalSequence (k := k) h hS).f.app I).hom)
  · rw [dite_eq_left rfl]
    refine (congrArg ((intervalSequence (k := k) h hS).f.app I) (congrArg ((-1 : ℤ) ^ pos i I.1 • ·)
      (Pi.single_eq_same (M := fun J => (pointDiagram k I).obj J) I
        (pointCoeff k L (x L) • pointOne k I)))).trans ?_
    exact (map_zsmul ((intervalSequence (k := k) h hS).f.app I).hom _ _).trans (congrArg _
      (map_smul ((intervalSequence (k := k) h hS).f.app I).hom _ _))

end Interval

/-- The vertex `i` and the edge `{0, 1}`. -/
abbrev Star (i : Fin 2) : Set (Finset (Fin 2)) := Set.Icc {i} univ

/-- The vertex of `Star i`. -/
abbrev Star.vertex (i : Fin 2) : Star i := ⟨{i}, le_rfl, subset_univ _⟩

/-- The edge of `Star i`. -/
abbrev Star.edge (i : Fin 2) : Star i := ⟨univ, subset_univ _, le_rfl⟩

theorem Star.vertex_lt_edge (i : Fin 2) : vertex i < edge i := by revert i; decide

theorem Star.eq_vertex_or_edge (i : Fin 2) (I : Star i) : I = vertex i ∨ I = edge i := by
  revert i; decide

theorem Star.dim_edge (i : Fin 2) : dim (edge i).1 = dim (vertex i).1 + 1 := by revert i; decide

/-- For the vertex `0` of the edge `{0, 1}` the omitted vertex `1` is at the position `1`: the class
of the extension is `-1`. -/
example [HasDerivedCategory.{v} (Star 0 ⥤ ModuleCat.{0} ℚ)] :
    (derivedObjectDiagramIso (pointDiagram ℚ (Star.vertex 0))).hom ≫ homClass _ _ 1
      (-⟨pointMap ℚ (Star.vertex 0) (Star.edge 0), pointMap_mem_closedHom (Star.vertex_lt_edge 0)
        (Star.eq_vertex_or_edge 0) (Star.dim_edge 0)⟩) =
      (shortExact_intervalSequence (k := ℚ) (Star.vertex_lt_edge 0)
        (Star.eq_vertex_or_edge 0)).singleδ ≫
          (derivedObjectDiagramIso (pointDiagram ℚ (Star.edge 0))).hom⟦(1 : ℤ)⟧' := by
  rw [← homClass_pointMap (i := 1) (Star.vertex_lt_edge 0) (Star.eq_vertex_or_edge 0) (by decide)
    (by decide) (Star.dim_edge 0), show pos (1 : Fin 2) (Star.edge 0).1 = 1 by decide, pow_one,
    neg_one_smul]

/-- For the vertex `1` of the edge `{0, 1}` the omitted vertex `0` is at the position `0`: the class
of the extension is `1`. -/
example [HasDerivedCategory.{v} (Star 1 ⥤ ModuleCat.{0} ℚ)] :
    (derivedObjectDiagramIso (pointDiagram ℚ (Star.vertex 1))).hom ≫ homClass _ _ 1
      ⟨pointMap ℚ (Star.vertex 1) (Star.edge 1), pointMap_mem_closedHom (Star.vertex_lt_edge 1)
        (Star.eq_vertex_or_edge 1) (Star.dim_edge 1)⟩ =
      (shortExact_intervalSequence (k := ℚ) (Star.vertex_lt_edge 1)
        (Star.eq_vertex_or_edge 1)).singleδ ≫
          (derivedObjectDiagramIso (pointDiagram ℚ (Star.edge 1))).hom⟦(1 : ℤ)⟧' := by
  rw [← homClass_pointMap (i := 0) (Star.vertex_lt_edge 1) (Star.eq_vertex_or_edge 1) (by decide)
    (by decide) (Star.dim_edge 1), show pos (0 : Fin 2) (Star.edge 1).1 = 0 by decide, pow_zero,
    one_smul]

/-! ### Gradings that do not span -/

section Ungraded

variable {ι : Type u} (S : Set (Finset ι)) (R : Type u) [CommRing R]

/-- The family with the modules `R` in which only `0` has a degree. -/
def ungraded : LocalFamily S R where
  obj _ := R
  grading _ _ := ⊥
  D := 0
  isLocal_D := .zero
  hasDegree_D := .zero _
  D_mul_self := zero_mul _

/-- The identity of this family is a closed local map of degree `0` with the class zero, though it
is not zero. So the object of the derived category is zero. -/
theorem isZero_derivedObject_ungraded [LinearOrder ι] [S.OrdConnected] [Finite S]
    [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)] :
    Limits.IsZero (ungraded S R).derivedObject := by
  have h1 : homClass (ungraded S R) (ungraded S R) 0 ⟨LinearMap.id, id_mem_closedHom⟩ = 0 :=
    homClass_eq_zero_of_forall_mem fun q x hx => funext fun I => mem_piGrading_iff.1 hx I
  rw [homClass_id, ← ShiftedHom.mk₀_zero _ _ 0 rfl] at h1
  exact (Limits.IsZero.iff_id_eq_zero _).2 ((ShiftedHom.homEquiv (0 : ℤ) rfl).injective h1)

end Ungraded

end FaceDiagram.LocalFamily
