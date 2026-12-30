/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.FineCover
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Covers with a partition of unity: examples

* `FaceDiagram.coverNerveIso`, `FaceDiagram.coverNerveIsoOfCone`: the nerve theorem for a simplicial
  complex that is covered by finitely many subcomplexes, if the nonempty intersections have the
  cohomology of a point, and in particular if they are cones. The complexes of
  the cochains on the intersections have partitions of unity, which do not commute with the
  coboundary.
* `FaceDiagram.Square.homology_one_cycle`: the cycle with four edges, covered by three arcs. The
  nerve is the boundary of a triangle, and so the cohomology in degree `1` is `ℚ`.
* `FaceDiagram.ThreePoints.acyclic_functions`, `FaceDiagram.ThreePoints.homotopy_apply`: the
  functions on three points, covered by two sets with two points, and the values of the homotopy.
* `FaceDiagram.ThreePoints.acyclic_functions_tensor`: the image under an additive functor.
-/

open CategoryTheory LinearMap Finset

universe w v u

namespace FaceDiagram

/-! ### Subcomplexes of a simplicial complex -/

section Restriction

variable {τ : Type v} [LinearOrder τ] {R : Type u} [Ring R] (V : ModuleCat.{max v w} R)

/-- The restriction of cochains with constant coefficients to a subcomplex. -/
def constRestrict {K K' : PreAbstractSimplicialComplex τ} (h : K'.faces ⊆ K.faces) :
    Cochain ((Functor.const K.faces).obj V) →ₗ[R] Cochain ((Functor.const K'.faces).obj V) :=
  LinearMap.funLeft R V (Set.inclusion h)

variable {V} in
theorem constRestrict_comp_cobd {K K' : PreAbstractSimplicialComplex τ} (h : K'.faces ⊆ K.faces) :
    constRestrict V h ∘ₗ cobd _ = cobd _ ∘ₗ constRestrict V h := by
  refine LinearMap.ext fun m => funext fun s => ?_
  refine (cobd_apply m ⟨s.1, h s.2⟩).trans
    (Eq.trans ?_ (cobd_apply (constRestrict V h m) s).symm)
  refine sum_congr rfl fun i hi => congrArg _ ?_
  by_cases hs : s.1.erase i ∈ K'.faces
  · exact (res_apply (I := (⟨_, h hs⟩ : K.faces)) (J := ⟨s.1, h s.2⟩) (erase_subset i s.1) m).trans
      (res_apply (I := (⟨_, hs⟩ : K'.faces)) (erase_subset i s.1) (constRestrict V h m)).symm
  · have h1 : s.1.erase i = ∅ := by
      by_contra h1
      exact hs ((K'.isRelLowerSet_faces s.2).2 (erase_subset i s.1) (ne_empty_iff_nonempty.1 h1))
    have h2 : s.1.erase i ∉ K.faces := h1 ▸ fun h2 => (K.isRelLowerSet_faces h2).1.ne_empty rfl
    rw [res_eq_zero _ hs, res_eq_zero _ h2]
    rfl

/-- The restriction to a subcomplex, as a morphism of complexes. -/
noncomputable def restrictComplex {K K' : PreAbstractSimplicialComplex τ}
    (h : K'.faces ⊆ K.faces) : cechFunctor.obj ((Functor.const K.faces).obj V) ⟶
      cechFunctor.obj ((Functor.const K'.faces).obj V) :=
  gradedComplexMap (hDD := cobd_mul_self _) (hDD' := cobd_mul_self _) (constRestrict V h)
    (fun n m hm => by
      rw [add_zero]
      exact mem_cochains_iff.2 fun s hs => mem_cochains_iff.1 hm ⟨s.1, h s.2⟩ hs)
    (constRestrict_comp_cobd h)

theorem constAugmentation_comp_restrictComplex {K K' : PreAbstractSimplicialComplex τ}
    (h : K'.faces ⊆ K.faces) :
    constAugmentation K V ≫ restrictComplex V h = constAugmentation K' V := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, constAugmentation_f, constAugmentation_f]
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V
  refine (Category.assoc e.hom _ _).trans (congrArg (e.hom ≫ ·) ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun s => ?_))
  by_cases hs : dim s.1 = 0
  · exact (constCochain_apply (I := ⟨s.1, h s.2⟩) x hs).trans (constCochain_apply x hs).symm
  · exact (constCochain_apply_of_ne (I := ⟨s.1, h s.2⟩) x hs).trans
      (constCochain_apply_of_ne x hs).symm

end Restriction

/-! ### The nerve theorem for simplicial complexes -/

section Subcomplexes

variable {ι τ : Type v} (L : PreAbstractSimplicialComplex τ)
  (A : ι → PreAbstractSimplicialComplex τ)

/-- The intersection of `L` with the complexes `A a` for `a ∈ I`. -/
def interComplex (I : Finset ι) : PreAbstractSimplicialComplex τ where
  faces := {s | s ∈ L.faces ∧ ∀ a ∈ I, s ∈ (A a).faces}
  isRelLowerSet_faces _ hs := ⟨(L.isRelLowerSet_faces hs.1).1, fun _ ht h =>
    ⟨(L.isRelLowerSet_faces hs.1).2 ht h, fun a ha =>
      ((A a).isRelLowerSet_faces (hs.2 a ha)).2 ht h⟩⟩

theorem interComplex_anti {I J : Finset ι} (h : I ⊆ J) :
    (interComplex L A J).faces ⊆ (interComplex L A I).faces :=
  fun _ hs => ⟨hs.1, fun a ha => hs.2 a (h ha)⟩

/-- The nerve of a family of subcomplexes: the sets of indices whose intersection is not empty. -/
def coverNerve : PreAbstractSimplicialComplex ι where
  faces := {I | I.Nonempty ∧ (interComplex L A I).faces.Nonempty}
  isRelLowerSet_faces _ hI := ⟨hI.1, fun _ hJ h =>
    ⟨h, hI.2.mono (interComplex_anti L A hJ)⟩⟩

variable [LinearOrder ι] [LinearOrder τ] {R : Type u} [Ring R] (V : ModuleCat.{max v w} R)

/-- The complexes of the cochains on the intersections. -/
noncomputable def coverDiagram :
    (Set.univ : Set (Finset ι)) ⥤ CochainComplex (ModuleCat.{max v w} R) ℤ where
  obj I := cechFunctor.obj ((Functor.const (interComplex L A I.1).faces).obj V)
  map f := restrictComplex V (interComplex_anti L A (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {L A}

/-- If every face of `L` is a face of one of the `A a`, there is a partition of unity in every
degree: choose for every face `s` an `a` such that `s` is a face of `A a`. It does not commute with
the coboundary. -/
noncomputable def coverFineStructure [Fintype ι] (hA : ∀ s ∈ L.faces, ∃ a, s ∈ (A a).faces)
    (q : ℤ) : FineStructure (coverDiagram L A V ⋙ HomologicalComplex.eval _ _ q) := by
  classical
  choose c hc using hA
  have key (a : ι) (I : Finset ι) (s : (interComplex L A I).faces) (h : c s.1 s.2.1 = a) :
      s.1 ∈ (interComplex L A (insert a I)).faces :=
    ⟨s.2.1, fun b hb => (mem_insert.1 hb).elim (fun e => (e.trans h.symm) ▸ hc s.1 s.2.1)
      (s.2.2 b)⟩
  let ρ (a : ι) (I : Finset ι) :
      Cochain ((Functor.const (interComplex L A (insert a I)).faces).obj V) →ₗ[R]
        Cochain ((Functor.const (interComplex L A I).faces).obj V) :=
    LinearMap.pi fun s => if h : c s.1 s.2.1 = a then
      LinearMap.proj (φ := fun _ : (interComplex L A (insert a I)).faces => V) ⟨s.1, key a I s h⟩
        else 0
  have hρ (a : ι) (I : Finset ι) (m) (s : (interComplex L A I).faces) :
      ρ a I m s = if h : c s.1 s.2.1 = a then m ⟨s.1, key a I s h⟩ else 0 := by
    rw [LinearMap.pi_apply]
    split_ifs <;> rfl
  exact
  { ρ a I := (ρ a I.1).restrict (p := cochains _ q) (q := cochains _ q) fun m hm =>
      mem_cochains_iff.2 fun s hs => by
        rw [hρ]
        split_ifs with h
        · exact mem_cochains_iff.1 hm ⟨s.1, key a I.1 s h⟩ hs
        · rfl
    map_ρ a I J h x := Subtype.ext <| funext fun s => by
      refine (hρ a I.1 x.1 ⟨s.1, s.2.1, fun b hb => s.2.2 b (h hb)⟩).trans
        (Eq.trans ?_ (hρ a J.1 _ s).symm)
      rfl
    sum_ρ I x := Subtype.ext <| funext fun s => by
      let N := (Functor.const (interComplex L A I.1).faces).obj V
      refine (map_sum (LinearMap.proj (φ := fun I => N.obj I) s ∘ₗ (cochains N q).subtype)
        _ _).trans ?_
      refine (sum_congr rfl fun a _ => hρ a I.1 _ s).trans ?_
      refine (sum_eq_single_of_mem (c s.1 s.2.1) (Finset.mem_univ _) fun a _ ha =>
        dite_eq_right ha.symm).trans ?_
      exact dite_eq_left rfl }

omit [LinearOrder ι] in
theorem isZero_coverDiagram_obj (I : (Set.univ : Set (Finset ι))) (h : I.1.Nonempty)
    (h' : I.1 ∉ (coverNerve L A).faces) : Limits.IsZero ((coverDiagram L A V).obj I) := by
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  ext n x
  exact Subtype.ext (funext fun s => absurd ⟨h, s.1, s.2⟩ h')

variable (L A) in
/-- The modules `V` in degree zero and the cochains on the nonempty intersections. -/
noncomputable def coverAugmentation :
    (Functor.const (coverNerve L A).faces).obj V ⋙
        HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⟶
      facesInclusion (coverNerve L A) ⋙ coverDiagram L A V where
  app I := constAugmentation (interComplex L A I.1) V
  naturality I J f := by
    let e := constAugmentation (interComplex L A J.1) V
    exact ((congrArg (· ≫ e) (CategoryTheory.Functor.map_id _ V)).trans (Category.id_comp e)).trans
      (constAugmentation_comp_restrictComplex V (interComplex_anti L A (leOfHom f))).symm

/-- The intersection over the empty set of indices is `L`. -/
noncomputable def interComplexEmptyIso :
    (coverDiagram L A V).obj (emptyFace ι) ≅ cechFunctor.obj ((Functor.const L.faces).obj V) where
  hom := restrictComplex V (K := interComplex L A ∅) (K' := L)
    fun _ hs => ⟨hs, fun _ ha => absurd ha (notMem_empty _)⟩
  inv := restrictComplex V (K := L) (K' := interComplex L A ∅) fun _ hs => hs.1
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **The nerve theorem for simplicial complexes.** Let the complex `L` be covered by finitely many
subcomplexes `A a`, such that every nonempty intersection of them has the cohomology of a point: the
map from `V` to its cochains is a quasi-isomorphism. Then the cohomology of `L` with coefficients in
`V` is the cohomology of the nerve. -/
noncomputable def coverNerveIso [Fintype ι] (hA : ∀ s ∈ L.faces, ∃ a, s ∈ (A a).faces)
    (h : ∀ I ∈ (coverNerve L A).faces, QuasiIso (constAugmentation (interComplex L A I) V))
    (n : ℤ) :
    (cechFunctor.obj ((Functor.const L.faces).obj V)).homology n ≅
      (cechFunctor.obj ((Functor.const (coverNerve L A).faces).obj V)).homology n :=
  have _ (I : (coverNerve L A).faces) : QuasiIso ((coverAugmentation L A V).app I) := h I.1 I.2
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (interComplexEmptyIso V).symm ≪≫
    nerveHomologyIso (coverFineStructure V hA) (isZero_coverDiagram_obj V)
      (coverAugmentation L A V) n

/-- The nerve theorem for a cover such that every nonempty intersection is a cone. -/
noncomputable def coverNerveIsoOfCone [Fintype ι] (hA : ∀ s ∈ L.faces, ∃ a, s ∈ (A a).faces)
    (hcone : ∀ I ∈ (coverNerve L A).faces, ∃ v, {v} ∈ (interComplex L A I).faces ∧
      ∀ s ∈ (interComplex L A I).faces, insert v s ∈ (interComplex L A I).faces) (n : ℤ) :
    (cechFunctor.obj ((Functor.const L.faces).obj V)).homology n ≅
      (cechFunctor.obj ((Functor.const (coverNerve L A).faces).obj V)).homology n :=
  coverNerveIso V hA (fun I hI => let ⟨_, hv, h⟩ := hcone I hI; quasiIso_constAugmentation hv h) n

end Subcomplexes

/-! ### A cycle of four edges, covered by three arcs -/

namespace Square

/-- The set `s` is a nonempty subset of one of the sets in `E`. -/
def IsFace (E : Finset (Finset (Fin 4))) (s : Finset (Fin 4)) : Prop :=
  s.Nonempty ∧ ∃ e ∈ E, s ⊆ e

instance (E : Finset (Finset (Fin 4))) : DecidablePred (IsFace E) :=
  fun s => inferInstanceAs (Decidable (s.Nonempty ∧ ∃ e ∈ E, s ⊆ e))

/-- The complex of the nonempty subsets of the sets in `E`. -/
def generated (E : Finset (Finset (Fin 4))) : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | IsFace E s}
  isRelLowerSet_faces _ := fun ⟨hs, e, he, h⟩ => ⟨hs, fun _ ht h' => ⟨h', e, he, ht.trans h⟩⟩

/-- The edges `01`, `12`, `23`, `03`. -/
def cycleEdges : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}, {0, 3}}

/-- The cycle with the vertices `0`, `1`, `2`, `3` and the edges `01`, `12`, `23`, `03`. -/
abbrev cycle : PreAbstractSimplicialComplex (Fin 4) := generated cycleEdges

/-- The edges of the three arcs: the edge `01`, the edge `12`, and the path `2`, `3`, `0`. -/
def arcEdges : Fin 3 → Finset (Finset (Fin 4)) := ![{{0, 1}}, {{1, 2}}, {{2, 3}, {0, 3}}]

/-- The three arcs. -/
abbrev arc (i : Fin 3) : PreAbstractSimplicialComplex (Fin 4) := generated (arcEdges i)

theorem exists_mem_arc : ∀ s ∈ cycle.faces, ∃ i, s ∈ (arc i).faces := by
  change ∀ s, IsFace cycleEdges s → ∃ i, IsFace (arcEdges i) s
  decide

/-- The nerve of the three arcs is the boundary of a triangle. -/
theorem coverNerve_eq : coverNerve cycle arc = Triangle.boundary := by
  refine PreAbstractSimplicialComplex.ext (Set.ext ?_)
  change ∀ I : Finset (Fin 3), (I.Nonempty ∧ ∃ s, IsFace cycleEdges s ∧
    ∀ a ∈ I, IsFace (arcEdges a) s) ↔ I.Nonempty ∧ I ≠ univ
  decide

/-- The arcs and their nonempty intersections are cones: the path `2`, `3`, `0` with the vertex `3`,
the other ones with any vertex. -/
theorem exists_cone : ∀ I ∈ (coverNerve cycle arc).faces, ∃ v,
    {v} ∈ (interComplex cycle arc I).faces ∧
      ∀ s ∈ (interComplex cycle arc I).faces, insert v s ∈ (interComplex cycle arc I).faces := by
  rw [coverNerve_eq]
  change ∀ I : Finset (Fin 3), I.Nonempty ∧ I ≠ univ → ∃ v : Fin 4,
    (IsFace cycleEdges {v} ∧ ∀ a ∈ I, IsFace (arcEdges a) {v}) ∧
      ∀ s : Finset (Fin 4), (IsFace cycleEdges s ∧ ∀ a ∈ I, IsFace (arcEdges a) s) →
        IsFace cycleEdges (insert v s) ∧ ∀ a ∈ I, IsFace (arcEdges a) (insert v s)
  decide

/-- The constant diagram `ℚ` on the boundary of the triangle. -/
noncomputable def constIsoDiagram : (Functor.const Triangle.boundary.faces).obj (ModuleCat.of ℚ ℚ) ≅
    Triangle.diagram 1 :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {I J} f => ModuleCat.hom_ext <|
    LinearMap.ext fun x : ℚ => by
      change x = Triangle.weight 1 I J * x
      rw [Triangle.weight, ite_self, one_mul]

/-- **The cohomology of the cycle of four edges.** By the nerve theorem it is the cohomology of the
boundary of a triangle, and so `H¹` is `ℚ`. The arc `2`, `3`,
`0` is a path of two edges, not a simplex. -/
theorem homology_one_cycle : Nonempty ((cechFunctor.obj
    ((Functor.const cycle.faces).obj (ModuleCat.of ℚ ℚ))).homology 1 ≃ₗ[ℚ] ℚ) := by
  have e1 := coverNerveIsoOfCone (ModuleCat.of ℚ ℚ) exists_mem_arc exists_cone 1
  rw [coverNerve_eq] at e1
  exact ⟨(e1 ≪≫ (HomologicalComplex.homologyFunctor _ _ 1).mapIso
    (cechFunctor.mapIso constIsoDiagram)).toLinearEquiv ≪≫ₗ Triangle.homology_one_diagram.some⟩

end Square

/-! ### Functions on a set of three points -/

namespace ThreePoints

/-- The cover of the set of the points `0`, `1`, `2` by `{0, 1}` and `{1, 2}`. -/
def cover : Fin 2 → Set (Fin 3) := ![{0, 1}, {1, 2}]

/-- The partition of unity `(1, 1/2, 0)`, `(0, 1/2, 1)`. -/
noncomputable def weights : Fin 2 → Fin 3 → ℚ := ![![1, 1 / 2, 0], ![0, 1 / 2, 1]]

theorem weights_eq_zero : ∀ a, ∀ x ∉ cover a, weights a x = 0 := by
  intro a x h
  fin_cases a <;> fin_cases x <;> simp [cover, weights] at h ⊢

theorem sum_weights (x : Fin 3) : ∑ a, weights a x = 1 := by
  fin_cases x <;> norm_num [weights, Fin.sum_univ_two]

/-- The partition of unity of the functions with values in `ℚ`. -/
noncomputable def fineStructure : FineStructure (functionsDiagram cover ℚ ℚ) :=
  functionsFineStructure ℚ weights weights_eq_zero sum_weights

/-- The sequence `0 → ℚ³ → ℚ² × ℚ² → ℚ → 0` of the functions on `{0, 1, 2}`, on `{0, 1}` and
`{1, 2}`, and on `{1}` is exact. -/
theorem acyclic_functions : (cechFunctor.obj (functionsDiagram cover ℚ ℚ)).Acyclic :=
  fineStructure.acyclic

/-- **Example** for `FaceDiagram.FineStructure.map`. The functions with values in `ℤ` on the same
sets have a partition of unity with integral values, `(1, 1, 0)` and `(0, 0, 1)`. So the sequence
`0 → ℤ³ → ℤ² × ℤ² → ℤ → 0` remains exact after the tensor product with every abelian group. -/
theorem acyclic_functions_tensor (V : ModuleCat.{0} ℤ) :
    (cechFunctor.obj (functionsDiagram cover ℤ ℤ ⋙ MonoidalCategory.tensorLeft V)).Acyclic :=
  ((functionsFineStructure (U := cover) ℤ ![![1, 1, 0], ![0, 0, 1]]
    (by intro a x h; fin_cases a <;> fin_cases x <;> simp [cover] at h ⊢)
    (by intro x; fin_cases x <;> simp [Fin.sum_univ_two])).map _).acyclic

/-- The homotopy maps the function `1` on the intersection `{1}` to the function with the value
`-1/2` at the point `1` of `{0, 1}`, and the function with the value `1/2` at the point `1` of
`{1, 2}`. Their difference at the point `1` is `1`. -/
theorem homotopy_apply (z : Cochain (functionsDiagram cover ℚ ℚ))
    (hz : ∀ x, (z ⟨univ, Set.mem_univ _⟩ : {x : Fin 3 // ∀ a ∈ univ, x ∈ cover a} → ℚ) x = 1) :
    (fineStructure.homotopy z ⟨{0}, Set.mem_univ _⟩ :
        {x : Fin 3 // ∀ a ∈ ({0} : Finset (Fin 2)), x ∈ cover a} → ℚ)
          ⟨1, by simp [cover]⟩ = -(1 / 2) ∧
      (fineStructure.homotopy z ⟨{1}, Set.mem_univ _⟩ :
        {x : Fin 3 // ∀ a ∈ ({1} : Finset (Fin 2)), x ∈ cover a} → ℚ)
          ⟨1, by simp [cover]⟩ = 1 / 2 := by
  have hz' (I : (Set.univ : Set (Finset (Fin 2)))) (hI : I.1 = univ)
      (x : {x : Fin 3 // ∀ a ∈ I.1, x ∈ cover a}) :
      (z I : {x : Fin 3 // ∀ a ∈ I.1, x ∈ cover a} → ℚ) x = 1 := by
    obtain ⟨I, _⟩ := I
    obtain rfl : I = univ := hI
    exact hz x
  have h1 (a b : Fin 2) (hab : ({a}ᶜ : Finset (Fin 2)) = {b}) (hu : insert b {a} = univ)
      (h : ∀ c ∈ ({a} : Finset (Fin 2)), (1 : Fin 3) ∈ cover c)
      (h' : ∀ c ∈ insert b ({a} : Finset (Fin 2)), (1 : Fin 3) ∈ cover c) :
      (fineStructure.homotopy z ⟨{a}, Set.mem_univ _⟩ :
        {x : Fin 3 // ∀ c ∈ ({a} : Finset (Fin 2)), x ∈ cover c} → ℚ) ⟨1, h⟩ =
          (-1 : ℤ) ^ pos b (insert b {a}) • weights b 1 := by
    refine (functionsFineStructure_homotopy_apply ℚ weights weights_eq_zero sum_weights z _
      _).trans ?_
    refine (sum_congr hab fun _ _ => rfl).trans ((sum_singleton _ _).trans (congrArg _ ?_))
    refine (mulExtend_apply (weights b) _ _ h').trans ?_
    rw [hz' ⟨insert b {a}, Set.mem_univ _⟩ hu, smul_eq_mul, mul_one]
  constructor
  · refine (h1 0 1 (by decide) (by decide) _ (by simp [cover])).trans ?_
    rw [show pos (1 : Fin 2) (insert 1 {0}) = 1 by decide]
    norm_num [weights]
  · refine (h1 1 0 (by decide) (by decide) _ (by simp [cover])).trans ?_
    rw [show pos (0 : Fin 2) (insert 0 {1}) = 0 by decide]
    norm_num [weights]

end ThreePoints

end FaceDiagram
