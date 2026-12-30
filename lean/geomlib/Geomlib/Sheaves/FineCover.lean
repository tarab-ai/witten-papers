/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalMap
import Geomlib.Sheaves.TotalSingle
import Geomlib.Sheaves.VertexInsertion

/-!
# Covers with a partition of unity

Let `X` be the union of the sets `U a`, for `a` in a finite linearly ordered set `ι`. The functions
on the intersections `⋂ a ∈ I, U a`, also for `I = ∅`, where the intersection is `X`, form a diagram
`M` on the set of all subsets of `ι`. A partition of unity `f a` gives maps
`ρ a I : M (I ∪ {a}) → M I`: multiplication by `f a`, and extension by zero. A diagram with maps of
this kind is called a diagram with a partition of unity, `FaceDiagram.FineStructure`. The complex of
its cochains is exact, with the contracting homotopy
`(h z) I = ∑ a ∉ I, (-1) ^ pos a (I ∪ {a}) • ρ a I (z (I ∪ {a}))`.

If `F` is a diagram of cochain complexes, for example of differential forms, and the modules in
every degree have a partition of unity, the complex `F ∅` is quasi-isomorphic to the total complex
of the diagram `F` on the nonempty sets. The differential of `F` commutes with the restrictions, and
it need not commute with the partitions of unity.

## Main definitions

* `FaceDiagram.FineStructure M`: a partition of unity on a diagram `M` on all subsets of `ι`.
  `FaceDiagram.FineStructure.map`, `FaceDiagram.FineStructure.const`: the image under an additive
  functor, and constant diagrams.
* `FaceDiagram.FineStructure.homotopy`: the contracting homotopy.
* `FaceDiagram.functionsFineStructure`: the functions on a cover of a set.
* `FaceDiagram.augmentationMap K F`: the map from `F ∅` to the total complex of `F` on the faces of
  a simplicial complex `K`.
* `FaceDiagram.constAugmentation K V`: the map from `V` to the cochains of `K` with coefficients in
  `V`.

## Main results

* `FaceDiagram.FineStructure.cobd_mul_homotopy_add`: `δ h + h δ = 1`.
* `FaceDiagram.FineStructure.acyclic`: the complex of the cochains is exact.
* `FaceDiagram.quasiIso_augmentationMap`: the augmentation is a quasi-isomorphism, if `F I = 0` for
  the nonempty `I` that are not faces of `K`.
* `FaceDiagram.nerveHomologyIso`: if moreover the complexes `F I`, for `I ≠ ∅`, have cohomology only
  in degree zero, the cohomology of `F ∅` is the cohomology of `K` with coefficients in the diagram
  of these modules.
* `FaceDiagram.quasiIso_constAugmentation`: the cohomology of a cone, for example of a simplex, with
  constant coefficients.

Examples are in `Geomlib.Sheaves.FineCoverExamples`.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, section 8: the exact sequence of
  the differential forms on a cover, and its homotopy.
-/

open CategoryTheory LinearMap Finset

universe w w' v u

namespace FaceDiagram

variable {ι : Type v} [LinearOrder ι] {R : Type u} [Ring R]

/-! ### The homotopy of a partition of unity -/

section Fine

variable [Fintype ι]

/-- **A diagram with a partition of unity.** Let `M` be a diagram of modules on all subsets of the
finite set `ι`, also the empty one. A partition of unity consists of linear maps
`ρ a I : M (I ∪ {a}) → M I` against the direction of the restrictions, natural in `I`, such that the
sum over `a` of the compositions `M I → M (I ∪ {a}) → M I` is the identity. -/
structure FineStructure (M : (Set.univ : Set (Finset ι)) ⥤ ModuleCat.{w} R) where
  /-- The multiplication by the function `a` of the partition, and extension by zero. -/
  ρ (a : ι) (I : (Set.univ : Set (Finset ι))) :
    M.obj ⟨insert a I.1, Set.mem_univ _⟩ →ₗ[R] M.obj I
  map_ρ (a : ι) (I J : (Set.univ : Set (Finset ι))) (h : I ≤ J)
    (x : M.obj ⟨insert a I.1, Set.mem_univ _⟩) : M.map (homOfLE h) (ρ a I x) =
      ρ a J (M.map (homOfLE (show (⟨insert a I.1, Set.mem_univ _⟩ : (Set.univ : Set (Finset ι))) ≤
        ⟨insert a J.1, Set.mem_univ _⟩ from insert_subset_insert a h)) x)
  sum_ρ (I : (Set.univ : Set (Finset ι))) (x : M.obj I) :
    ∑ a, ρ a I (M.map (homOfLE (show I ≤ ⟨insert a I.1, Set.mem_univ _⟩ from
      subset_insert a I.1)) x) = x

namespace FineStructure

variable {M : (Set.univ : Set (Finset ι)) ⥤ ModuleCat.{w} R} (E : FineStructure M)

/-- The homotopy of a partition of unity: the sum of the insertions of all vertices. -/
noncomputable def homotopy : Module.End R (Cochain M) := ∑ a, insertVertex fun I _ => E.ρ a I

/-- The formula `(h z) I = ∑ a ∉ I, (-1) ^ pos a (I ∪ {a}) • ρ a I (z (I ∪ {a}))`. -/
theorem homotopy_apply (z : Cochain M) (I : (Set.univ : Set (Finset ι))) :
    E.homotopy z I = ∑ a ∈ I.1ᶜ, (-1 : ℤ) ^ pos a (insert a I.1) •
      E.ρ a I (z ⟨insert a I.1, Set.mem_univ _⟩) := by
  rw [homotopy, LinearMap.sum_apply, Finset.sum_apply, ← sum_add_sum_compl I.1,
    sum_eq_zero fun a ha => insertVertex_apply_of_mem z ha, zero_add]
  exact sum_congr rfl fun a ha => insertVertex_apply z (mem_compl.1 ha) (Set.mem_univ _)

theorem hasDegree_homotopy : HasDegree (cochains M) (cochains M) (-1) E.homotopy :=
  HasDegree.sum fun _ _ => hasDegree_insertVertex

/-- **A partition of unity gives a contracting homotopy** of the complex
`M ∅ → ∏ M {a} → ∏ M {a, b} → …`. -/
theorem cobd_mul_homotopy_add : cobd M * E.homotopy + E.homotopy * cobd M = 1 := by
  refine LinearMap.ext fun z => funext fun I => ?_
  have h (a : ι) := cobd_insertVertex_add (ρ := fun I _ => E.ρ a I)
    (fun I J h _ _ x => E.map_ρ a I J h x) z I (Set.mem_univ _)
      fun i _ hi => absurd (Set.mem_univ _) hi
  rw [homotopy, mul_sum, sum_mul, ← sum_add_distrib, LinearMap.sum_apply, Finset.sum_apply]
  exact (sum_congr rfl fun a _ => h a).trans (E.sum_ρ I (z I))

/-- The contracting homotopy, as a homotopy of complexes. -/
noncomputable def homotopyIdZero : Homotopy (𝟙 (cechFunctor.obj M)) 0 :=
  (gradedComplexHomotopy (D := cobd M) (D' := cobd M) (hDD := cobd_mul_self M)
    (hDD' := cobd_mul_self M) (hD := hasDegree_cobd) (hD' := hasDegree_cobd) (f := LinearMap.id)
    (hf := .id) (h := rfl) (f' := 0) (hf' := .zero 0) (hh := by rw [zero_comp, comp_zero])
    E.homotopy E.hasDegree_homotopy (by
      rw [sub_zero]; exact E.cobd_mul_homotopy_add.symm)).trans (Homotopy.ofEq (by
        ext n x
        rfl))

include E in
/-- **The complex of a diagram with a partition of unity is exact.** -/
theorem acyclic : (cechFunctor.obj M).Acyclic := fun n =>
  exactAt_cechFunctor_iff.2 fun m hm h0 => ⟨E.homotopy m, E.hasDegree_homotopy n m hm, by
    have h1 := LinearMap.congr_fun E.cobd_mul_homotopy_add m
    rwa [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, h0, map_zero, add_zero] at h1⟩

/-- An additive functor maps partitions of unity to partitions of unity. -/
def map {R' : Type*} [Ring R'] (Φ : ModuleCat.{w} R ⥤ ModuleCat.{w'} R') [Φ.Additive] :
    FineStructure (M ⋙ Φ) where
  ρ a I := (Φ.map (ModuleCat.ofHom (E.ρ a I))).hom
  map_ρ a I J h x := by
    have h1 : ModuleCat.ofHom (E.ρ a I) ≫ M.map (homOfLE h) =
        M.map (homOfLE (show (⟨insert a I.1, Set.mem_univ _⟩ : (Set.univ : Set (Finset ι))) ≤
          ⟨insert a J.1, Set.mem_univ _⟩ from insert_subset_insert a h)) ≫
            ModuleCat.ofHom (E.ρ a J) := ModuleCat.hom_ext (LinearMap.ext (E.map_ρ a I J h))
    have h2 := congrArg Φ.map h1
    rw [Φ.map_comp, Φ.map_comp] at h2
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) x
  sum_ρ I x := by
    have h1 : ∑ a, M.map (homOfLE (show I ≤ ⟨insert a I.1, Set.mem_univ _⟩ from
        subset_insert a I.1)) ≫ ModuleCat.ofHom (E.ρ a I) = 𝟙 (M.obj I) :=
      ModuleCat.hom_ext (LinearMap.ext fun x => by
        rw [ModuleCat.hom_sum, LinearMap.sum_apply]
        exact E.sum_ρ I x)
    have h2 := congrArg Φ.map h1
    rw [Φ.map_sum, Φ.map_id] at h2
    have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) x
    rw [ModuleCat.hom_sum, LinearMap.sum_apply] at h3
    refine (sum_congr rfl fun a _ => ?_).trans h3
    rw [Φ.map_comp]
    rfl

variable (X : ModuleCat.{w} R) in
/-- The partition of unity of a constant diagram that is `1` at the vertex `v` and `0` at the other
vertices. -/
def const (v : ι) : FineStructure (ι := ι) ((Functor.const _).obj X) where
  ρ a _ := if a = v then LinearMap.id else 0
  map_ρ _ _ _ _ _ := rfl
  sum_ρ I x := by
    refine (sum_eq_single_of_mem v (Finset.mem_univ v) fun a _ ha => ?_).trans ?_
    · rw [ite_eq_right ha, LinearMap.zero_apply]
    · rw [ite_eq_left rfl]
      rfl

end FineStructure

/-- The augmented cochain complex of a constant diagram on all subsets of a finite nonempty set is
exact. -/
theorem acyclic_const [Nonempty ι] (X : ModuleCat.{w} R) :
    (cechFunctor.obj ((Functor.const (Set.univ : Set (Finset ι))).obj X)).Acyclic :=
  (FineStructure.const X (Classical.arbitrary ι)).acyclic

end Fine

/-! ### The augmentation -/

section Augmentation

variable (K : PreAbstractSimplicialComplex ι) (M : (Set.univ : Set (Finset ι)) ⥤ ModuleCat.{w} R)

/-- The empty set as an index. -/
abbrev emptyFace (ι : Type v) : (Set.univ : Set (Finset ι)) := ⟨∅, Set.mem_univ _⟩

/-- The inclusion of the faces of a simplicial complex into the set of all finite sets. -/
abbrev facesInclusion : K.faces ⥤ (Set.univ : Set (Finset ι)) :=
  Monotone.functor (f := fun I : K.faces => ⟨I.1, Set.mem_univ _⟩) fun _ _ h => h

variable {K M}

variable (K M) in
/-- The restriction of the elements of `M ∅` to the vertices of `K`, as cochains of degree `0`. -/
noncomputable def augmentation : M.obj (emptyFace ι) →ₗ[R] Cochain (facesInclusion K ⋙ M) :=
  LinearMap.pi fun J => if dim J.1 = 0 then
    (M.map (homOfLE (show emptyFace ι ≤ (facesInclusion K).obj J from empty_subset _))).hom else 0

omit [LinearOrder ι] in
theorem augmentation_apply (x : M.obj (emptyFace ι)) {J : K.faces} (h : dim J.1 = 0) :
    augmentation K M x J =
      M.map (homOfLE (show emptyFace ι ≤ (facesInclusion K).obj J from empty_subset _)) x := by
  rw [augmentation, LinearMap.pi_apply, ite_eq_left h]

omit [LinearOrder ι] in
theorem augmentation_apply_of_ne (x : M.obj (emptyFace ι)) {J : K.faces} (h : dim J.1 ≠ 0) :
    augmentation K M x J = 0 := by
  rw [augmentation, LinearMap.pi_apply, ite_eq_right h, LinearMap.zero_apply]

/-- The components of the coboundary at the faces of `K`, for a cochain of a diagram on all finite
sets. -/
theorem cobd_apply_faces (m : Cochain M) (J : K.faces) :
    cobd M m ((facesInclusion K).obj J) =
      cobd (facesInclusion K ⋙ M) (fun I => m ((facesInclusion K).obj I)) J +
        augmentation K M (m (emptyFace ι)) J := by
  have hJ := K.isRelLowerSet_faces J.2
  rw [cobd_apply, cobd_apply]
  by_cases h : dim J.1 = 0
  · obtain ⟨i, hi⟩ : ∃ i, J.1 = {i} := card_eq_one.1 (by unfold dim at h; omega)
    have h1 (j) (hj : j ∈ J.1) : J.1.erase j = ∅ := by
      rw [hi, mem_singleton] at hj
      rw [hi, hj, erase_singleton]
    have h3 : ∑ j ∈ J.1, (-1 : ℤ) ^ pos j J.1 • res (facesInclusion K ⋙ M) (J.1.erase j) J
        (fun I => m ((facesInclusion K).obj I)) = 0 := sum_eq_zero fun j hj => by
      rw [h1 j hj, res_eq_zero J fun h3 => (K.isRelLowerSet_faces h3).1.ne_empty rfl,
        LinearMap.zero_apply, smul_zero]
    have h2 : pos i J.1 = 0 := by rw [hi]; simp [pos, filter_singleton]
    have hiJ : i ∈ J.1 := hi ▸ mem_singleton_self i
    have h4 : ∑ j ∈ J.1, (-1 : ℤ) ^ pos j J.1 • res M (J.1.erase j) ((facesInclusion K).obj J) m =
        res M ∅ ((facesInclusion K).obj J) m := by
      rw [sum_eq_single_of_mem i hiJ fun j hj hji => absurd (mem_singleton.1 (hi ▸ hj)) hji, h2,
        pow_zero, one_smul, h1 i hiJ]
    rw [augmentation_apply _ h, h3, zero_add]
    exact h4.trans (res_apply (I := emptyFace ι) (empty_subset _) m)
  · rw [augmentation_apply_of_ne _ h, add_zero]
    refine sum_congr rfl fun i hi => congrArg _ ?_
    have h1 : J.1.erase i ∈ K.faces := hJ.2 (erase_subset i J.1) (card_pos.1 (by
      have := card_erase_add_one hi
      have := card_pos.2 hJ.1
      unfold dim at h
      omega))
    exact (res_apply (I := (facesInclusion K).obj ⟨_, h1⟩) (erase_subset i J.1) m).trans
      (res_apply (M := facesInclusion K ⋙ M) (I := (⟨_, h1⟩ : K.faces)) (erase_subset i J.1)
        fun I => m ((facesInclusion K).obj I)).symm

/-- The augmentation is a cocycle. -/
theorem cobd_comp_augmentation : cobd (facesInclusion K ⋙ M) ∘ₗ augmentation K M = 0 := by
  classical
  refine LinearMap.ext fun x => funext fun J => ?_
  -- the coboundary of the cochain that is `x` at the empty set and zero elsewhere
  let m : Cochain M := cobd M (Pi.single (emptyFace ι) x)
  have h1 : (fun I => m ((facesInclusion K).obj I)) = augmentation K M x := by
    funext I
    refine (cobd_apply_faces _ I).trans ?_
    rw [Pi.single_eq_same, add_eq_right]
    have h4 : (fun I' => (Pi.single (emptyFace ι) x : Cochain M) ((facesInclusion K).obj I')) =
        (0 : Cochain (facesInclusion K ⋙ M)) := by
      funext I'
      rw [Pi.single_eq_of_ne fun h => (K.isRelLowerSet_faces I'.2).1.ne_empty
        (congrArg Subtype.val h)]
      rfl
    rw [h4, map_zero, Pi.zero_apply]
  have h2 : m (emptyFace ι) = 0 := (cobd_apply _ _).trans sum_empty
  have h3 := cobd_apply_faces (K := K) m J
  rw [h1, h2, map_zero, Pi.zero_apply, add_zero] at h3
  have h4 : cobd M m = 0 := LinearMap.congr_fun (cobd_mul_self M) _
  rw [h4] at h3
  exact h3.symm

variable (d : M ⟶ M)

theorem totalCobd_apply_faces (m : Cochain M) (J : K.faces) :
    totalCobd M d m ((facesInclusion K).obj J) =
      totalCobd (facesInclusion K ⋙ M) (Functor.whiskerLeft (facesInclusion K) d)
          (fun I => m ((facesInclusion K).obj I)) J +
        augmentation K M (m (emptyFace ι)) J := by
  rw [totalCobd, totalCobd, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply, Pi.add_apply,
    cobd_apply_faces m J, ← add_assoc]
  rfl

theorem totalCobd_apply_emptyFace (m : Cochain M) :
    totalCobd M d m (emptyFace ι) = -(d.app (emptyFace ι) (m (emptyFace ι))) := by
  rw [totalCobd_apply]
  simp

/-- The augmentation commutes with the differentials. -/
theorem augmentation_comp :
    augmentation K M ∘ₗ (d.app (emptyFace ι)).hom =
      totalCobd (facesInclusion K ⋙ M) (Functor.whiskerLeft (facesInclusion K) d) ∘ₗ
        augmentation K M := by
  refine LinearMap.ext fun x => funext fun J => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, totalCobd, LinearMap.add_apply,
    ← LinearMap.comp_apply (cobd _), cobd_comp_augmentation, LinearMap.zero_apply, add_zero,
    mul_apply_eq_comp, dimSign_apply, cochainMap_apply]
  by_cases h : dim J.1 = 0
  · rw [augmentation_apply _ h, augmentation_apply _ h, show #J.1 = 1 by unfold dim at h; omega]
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (d.naturality (homOfLE
      (show emptyFace ι ≤ (facesInclusion K).obj J from empty_subset _)))) x
    refine h1.symm.trans ?_
    simp
  · rw [augmentation_apply_of_ne _ h, augmentation_apply_of_ne _ h, map_zero, smul_zero]

end Augmentation

/-! ### Complexes of diagrams with a partition of unity -/

section Complexes

variable (K : PreAbstractSimplicialComplex ι)
  (F : (Set.univ : Set (Finset ι)) ⥤ CochainComplex (ModuleCat.{max v w} R) ℤ)

omit [LinearOrder ι] in
theorem hasDegree_augmentation :
    HasDegree (prodGrading (F.obj (emptyFace ι))) (totalGrading (facesInclusion K ⋙ F)) 0
      (augmentation K (F ⋙ prodFunctor)) := by
  intro n x hx
  refine mem_piGrading_iff.2 fun J => ?_
  by_cases h : dim J.1 = 0
  · rw [augmentation_apply _ h, h, sub_zero]
    exact hasDegree_prodFunctor_map _ n x hx
  · rw [augmentation_apply_of_ne _ h]
    exact Submodule.zero_mem _

/-- The augmentation on the complex of the products. -/
private noncomputable def augmentationAux :
    gradedComplex (prodGrading (F.obj (emptyFace ι))) (prodD.app (F.obj (emptyFace ι))).hom
      (hasDegree_prodD _) (congrArg ModuleCat.Hom.hom (NatTrans.congr_app prodD_comp_prodD _)) ⟶
        totalFunctor.obj (facesInclusion K ⋙ F) :=
  gradedComplexMap (hDD' := totalCobd_prodD_mul_self _) (augmentation K (F ⋙ prodFunctor))
    (hasDegree_augmentation K F) (augmentation_comp (Functor.whiskerLeft F prodD))

/-- **The augmentation** from the complex `F ∅` to the total complex of the diagram on the faces of
`K`, by the restrictions to the vertices. -/
noncomputable def augmentationMap :
    F.obj (emptyFace ι) ⟶ totalFunctor.obj (facesInclusion K ⋙ F) :=
  (prodComplexIso _).inv ≫ augmentationAux K F

variable [Fintype ι] {K F}

/-- The partition of unity on the products of the modules in all degrees. -/
def FineStructure.prod (E : ∀ q, FineStructure (F ⋙ HomologicalComplex.eval _ _ q)) :
    FineStructure (F ⋙ prodFunctor) where
  ρ a I := LinearMap.pi fun q => (E q).ρ a I ∘ₗ
    LinearMap.proj (φ := fun q => (F.obj ⟨insert a I.1, Set.mem_univ _⟩).X q) q
  map_ρ a I J h x := funext fun q => (E q).map_ρ a I J h _
  sum_ρ I x := funext fun q => by
    refine Eq.trans ?_ ((E q).sum_ρ I ((x : ∀ q, (F.obj I).X q) q))
    exact Finset.sum_apply q _ _

variable (E : ∀ q, FineStructure (F ⋙ HomologicalComplex.eval _ _ q))

theorem hasDegree_prod_homotopy :
    HasDegree (totalGrading F) (totalGrading F) (-1) (FineStructure.prod E).homotopy := by
  refine HasDegree.sum fun a _ => fun n z hz => mem_totalGrading_iff.2 fun I q hq => ?_
  by_cases h : a ∈ I.1
  · exact congrFun (insertVertex_apply_of_mem z h) q
  · have h1 : (z ⟨insert a I.1, Set.mem_univ _⟩ : ∀ q, (F.obj ⟨insert a I.1, Set.mem_univ _⟩).X q)
        q = 0 := mem_totalGrading_iff.1 hz _ q (by
      have := dim_erase (mem_insert_self a I.1)
      rw [erase_insert h] at this
      change q + dim (insert a I.1) ≠ n
      omega)
    refine (congrFun (insertVertex_apply z h (Set.mem_univ _)) q).trans ?_
    refine Eq.trans (congrArg (fun y => (-1 : ℤ) ^ pos a (insert a I.1) • (E q).ρ a I y) h1) ?_
    rw [map_zero, smul_zero]

include E in
/-- The total complex of a complex of diagrams with partitions of unity is exact. The differential
need not commute with the partitions of unity. -/
theorem isExactAt_totalCobd (n : ℤ) : IsExactAt (totalGrading F)
    (totalCobd (F ⋙ prodFunctor) (Functor.whiskerLeft F prodD)) 1 n := by
  let D := totalCobd (F ⋙ prodFunctor) (Functor.whiskerLeft F prodD)
  let h := (FineStructure.prod E).homotopy
  have hD : HasDegree (totalGrading F) (totalGrading F) 1 D := hasDegree_totalCobd_prodD F
  have hh : HasDegree (totalGrading F) (totalGrading F) (-1) h := hasDegree_prod_homotopy E
  -- induction over the sizes of the sets at which `x` is not zero
  have key (r : ℕ) : ∀ x ∈ totalGrading F n, D x = 0 → (∀ I, r ≤ #I.1 → x I = 0) →
      ∃ y ∈ totalGrading F (n - 1), D y = x := by
    induction r with
    | zero =>
      intro x _ _ hx
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact funext fun I => (hx I bot_le).symm⟩
    | succ r ih =>
      intro x hx h0 hr
      have hhx : h x ∈ totalGrading F (n - 1) := hh n x hx
      have h1 : D (x - D (h x)) = 0 := by
        rw [map_sub, h0, zero_sub, neg_eq_zero]
        exact LinearMap.congr_fun (totalCobd_prodD_mul_self F) (h x)
      -- the difference is `-(h η x + η h x)`, where `η` is the part of `D` without the coboundary
      have h2 (I) (hI : r ≤ #I.1) : (x - D (h x)) I = 0 := by
        have h3 (y : Cochain (F ⋙ prodFunctor)) (hy : ∀ I, r + 1 ≤ #I.1 → y I = 0) : h y I = 0 := by
          refine (FineStructure.homotopy_apply _ y I).trans (sum_eq_zero fun a ha => ?_)
          rw [hy, map_zero, smul_zero]
          rw [card_insert_of_notMem (mem_compl.1 ha)]
          omega
        let η := dimSign (F ⋙ prodFunctor) * cochainMap (Functor.whiskerLeft F prodD)
        have h4 : cobd (F ⋙ prodFunctor) x = -η x := (neg_eq_of_add_eq_zero_right h0).symm
        have h5 : cobd (F ⋙ prodFunctor) (h x) + h (cobd (F ⋙ prodFunctor) x) = x :=
          LinearMap.congr_fun (FineStructure.prod E).cobd_mul_homotopy_add x
        have h6 : x - D (h x) = -(h (η x) + η (h x)) := by
          rw [h4, map_neg] at h5
          calc x - D (h x) = cobd (F ⋙ prodFunctor) (h x) + -h (η x) -
                (η (h x) + cobd (F ⋙ prodFunctor) (h x)) := by rw [h5]; rfl
            _ = _ := by abel
        have h7 : h (η x) I = 0 := h3 _ fun I' hI' => by
          rw [mul_apply_eq_comp, dimSign_apply, cochainMap_apply, hr I' hI', map_zero, smul_zero]
        have h8 : η (h x) I = 0 := by
          rw [mul_apply_eq_comp, dimSign_apply, cochainMap_apply, h3 x hr, map_zero, smul_zero]
        rw [h6, Pi.neg_apply, Pi.add_apply, h7, h8, add_zero, neg_zero]
      obtain ⟨y, hy, hyx⟩ := ih (x - D (h x))
        (Submodule.sub_mem _ hx (hD.apply_mem (sub_add_cancel n 1) hhx)) h1 h2
      exact ⟨y + h x, Submodule.add_mem _ hy hhx, by rw [map_add, hyx, sub_add_cancel]⟩
  exact fun x hx h0 => key (Fintype.card ι + 1) x hx h0 fun I hI =>
    absurd (card_le_univ I.1) (by omega)

/-! ### The nerve -/

section Glue

/-- The cochain with the value `x` at the empty set, the values `z` at the faces of `K` and the
value zero at the other sets. -/
private noncomputable def glue {M : (Set.univ : Set (Finset ι)) ⥤ ModuleCat.{w} R}
    (x : M.obj (emptyFace ι)) (z : Cochain (facesInclusion K ⋙ M)) : Cochain M := by
  classical
  exact fun I => if h : I.1 ∈ K.faces then z ⟨I.1, h⟩ else if h' : I.1 = ∅ then
    M.map (homOfLE (show emptyFace ι ≤ I from empty_subset _)) x else 0

variable {M : (Set.univ : Set (Finset ι)) ⥤ ModuleCat.{w} R} (x : M.obj (emptyFace ι))
  (z : Cochain (facesInclusion K ⋙ M))

omit [Fintype ι] in
private theorem glue_faces (I : K.faces) : glue x z ((facesInclusion K).obj I) = z I :=
  dite_eq_left I.2

omit [Fintype ι] in
private theorem glue_emptyFace : glue x z (emptyFace ι) = x := by
  have h : ∅ ∉ K.faces := fun h => (K.isRelLowerSet_faces h).1.ne_empty rfl
  rw [glue, dite_eq_right h, dite_eq_left rfl]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.map_id (emptyFace ι))) x

omit [LinearOrder ι] [Fintype ι] in
private theorem cochain_ext
    (hM : ∀ I : (Set.univ : Set (Finset ι)), I.1.Nonempty → I.1 ∉ K.faces → ∀ y : M.obj I, y = 0)
    {m m' : Cochain M} (h : m (emptyFace ι) = m' (emptyFace ι))
    (h' : ∀ I : K.faces, m ((facesInclusion K).obj I) = m' ((facesInclusion K).obj I)) :
    m = m' := by
  funext I
  by_cases hI : I.1 ∈ K.faces
  · exact h' ⟨I.1, hI⟩
  · obtain h1 | h1 := I.1.eq_empty_or_nonempty
    · obtain rfl : I = emptyFace ι := Subtype.ext h1
      exact h
    · rw [hM I h1 hI (m I), hM I h1 hI (m' I)]

end Glue

include E in
theorem isQuasiIsoAt_augmentation
    (hK : ∀ I : (Set.univ : Set (Finset ι)), I.1.Nonempty → I.1 ∉ K.faces → Limits.IsZero (F.obj I))
    (n : ℤ) : IsQuasiIsoAt (prodGrading (F.obj (emptyFace ι)))
      (totalGrading (facesInclusion K ⋙ F)) (prodD.app (F.obj (emptyFace ι))).hom
      (totalCobd ((facesInclusion K ⋙ F) ⋙ prodFunctor)
        (Functor.whiskerLeft (facesInclusion K ⋙ F) prodD))
      (augmentation K (F ⋙ prodFunctor)) 1 n := by
  let M := F ⋙ prodFunctor
  let D : Module.End R (Cochain M) := totalCobd M (Functor.whiskerLeft F prodD)
  have hM (I : (Set.univ : Set (Finset ι))) (h : I.1.Nonempty) (h' : I.1 ∉ K.faces)
      (y : M.obj I) : y = 0 := funext fun q =>
    (ModuleCat.subsingleton_of_isZero
      ((HomologicalComplex.eval _ _ q).map_isZero (hK I h h'))).elim _ _
  -- the degree of a cochain that is given at the empty set and at the faces of `K`
  have hglue {m : ℤ} {x : M.obj (emptyFace ι)} {z : Cochain (facesInclusion K ⋙ M)}
      (hx : x ∈ prodGrading (F.obj (emptyFace ι)) (m + 1))
      (hz : z ∈ totalGrading (facesInclusion K ⋙ F) m) : glue x z ∈ totalGrading F m := by
    refine mem_piGrading_iff.2 fun I => ?_
    by_cases hI : I.1 ∈ K.faces
    · rw [show glue x z I = z ⟨I.1, hI⟩ from glue_faces x z ⟨I.1, hI⟩]
      exact mem_piGrading_iff.1 hz ⟨I.1, hI⟩
    · obtain h1 | h1 := I.1.eq_empty_or_nonempty
      · obtain rfl : I = emptyFace ι := Subtype.ext h1
        rw [glue_emptyFace, show m - dim (emptyFace ι).1 = m + 1 by simp [dim]]
        exact hx
      · rw [hM I h1 hI (glue x z I)]
        exact Submodule.zero_mem _
  have hempty {m : ℤ} {y : Cochain M} (hy : y ∈ totalGrading F m) :
      y (emptyFace ι) ∈ prodGrading (F.obj (emptyFace ι)) (m + 1) := by
    have h1 := mem_piGrading_iff.1 hy (emptyFace ι)
    rwa [show m - dim (emptyFace ι).1 = m + 1 by simp [dim]] at h1
  -- the differential of such a cochain
  have hDfaces (y : Cochain M) (I : K.faces) : D y ((facesInclusion K).obj I) =
      totalCobd (facesInclusion K ⋙ M) (Functor.whiskerLeft (facesInclusion K)
        (Functor.whiskerLeft F prodD)) (fun I => y ((facesInclusion K).obj I)) I +
          augmentation K M (y (emptyFace ι)) I := totalCobd_apply_faces _ y I
  have hglue' (x : M.obj (emptyFace ι)) (z : Cochain (facesInclusion K ⋙ M)) :
      (fun I => glue x z ((facesInclusion K).obj I)) = z := funext fun I => glue_faces x z I
  refine ⟨fun x hx hx0 ⟨w, hw, hwx⟩ => ?_, fun z hz hz0 => ?_⟩
  · have h0 : D (glue (-x) w) = 0 := by
      refine cochain_ext hM ?_ fun I => ?_
      · refine (totalCobd_apply_emptyFace _ _).trans ?_
        rw [glue_emptyFace, map_neg, neg_neg]
        exact hx0
      · rw [hDfaces, hglue', glue_emptyFace, map_neg, Pi.neg_apply, ← sub_eq_add_neg]
        exact sub_eq_zero.2 (congrFun hwx I)
    obtain ⟨u, hu, hux⟩ := isExactAt_totalCobd E (n - 1) (glue (-x) w)
      (hglue (by rw [sub_add_cancel]; exact Submodule.neg_mem _ hx) hw) h0
    refine ⟨u (emptyFace ι), by simpa using hempty hu, ?_⟩
    have h1 := congrFun hux (emptyFace ι)
    rw [totalCobd_apply_emptyFace, glue_emptyFace] at h1
    exact neg_injective h1
  · have h0 : D (glue 0 z) = 0 := by
      refine cochain_ext hM ?_ fun I => ?_
      · refine (totalCobd_apply_emptyFace _ _).trans ?_
        rw [glue_emptyFace, map_zero, neg_zero]
        rfl
      · rw [hDfaces, hglue', glue_emptyFace, map_zero, Pi.zero_apply, add_zero]
        exact congrFun hz0 I
    obtain ⟨y, hy, hyx⟩ := isExactAt_totalCobd E n (glue 0 z)
      (hglue (Submodule.zero_mem _) hz) h0
    refine ⟨y (emptyFace ι), by simpa using hempty hy, ?_,
      -fun I => y ((facesInclusion K).obj I), Submodule.neg_mem _ ?_, ?_⟩
    · have h1 := congrFun hyx (emptyFace ι)
      rw [totalCobd_apply_emptyFace, glue_emptyFace] at h1
      exact neg_eq_zero.1 h1
    · exact mem_piGrading_iff.2 fun I => mem_piGrading_iff.1 hy _
    · rw [map_neg, eq_sub_iff_add_eq, neg_add_eq_sub, sub_eq_iff_eq_add']
      funext I
      have h1 := congrFun hyx ((facesInclusion K).obj I)
      rw [glue_faces] at h1
      exact h1.symm.trans (hDfaces y I)

include E in
/-- **The nerve of a cover with partitions of unity.** Let `F` be a diagram of cochain complexes on
all subsets of a finite set, such that for every degree the diagram of the modules has a partition
of unity, and let `F I` be zero for the nonempty `I` that are not faces of `K`. Then the
augmentation from `F ∅` to the total complex over the faces of `K` is a quasi-isomorphism. -/
theorem quasiIso_augmentationMap
    (hK : ∀ I : (Set.univ : Set (Finset ι)), I.1.Nonempty → I.1 ∉ K.faces →
      Limits.IsZero (F.obj I)) :
    QuasiIso (augmentationMap K F) := by
  have h : QuasiIso (augmentationAux K F) :=
    ⟨fun n => quasiIsoAt_gradedComplexMap_iff.2 (isQuasiIsoAt_augmentation E hK n)⟩
  unfold augmentationMap
  infer_instance

end Complexes

/-! ### The cohomology of the nerve -/

section Nerve

variable [Fintype ι] {K : PreAbstractSimplicialComplex ι} [Finite K.faces]
  {F : (Set.univ : Set (Finset ι)) ⥤ CochainComplex (ModuleCat.{max v w} R) ℤ}

/-- **The cohomology of the nerve.** Let `F` be a diagram of cochain complexes with partitions of
unity, zero at the nonempty sets that are not faces of `K`. Let `G` be a diagram of modules on `K`
with quasi-isomorphisms `ψ` from `G I`, in degree zero, to `F I`; so `F I` has cohomology only in
degree zero, for `I ≠ ∅`. Then the cohomology of `F ∅` is the cohomology of the diagram `G`. -/
noncomputable def nerveHomologyIso
    (E : ∀ q, FineStructure (F ⋙ HomologicalComplex.eval _ _ q))
    (hK : ∀ I : (Set.univ : Set (Finset ι)), I.1.Nonempty → I.1 ∉ K.faces →
      Limits.IsZero (F.obj I)) {G : K.faces ⥤ ModuleCat.{max v w} R}
    (ψ : G ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⟶ facesInclusion K ⋙ F)
    [∀ I, QuasiIso (ψ.app I)] (n : ℤ) :
    (F.obj (emptyFace ι)).homology n ≅ (cechFunctor.obj G).homology n :=
  have := quasiIso_augmentationMap E hK
  have := quasiIso_totalFunctor_map ψ
  asIso (HomologicalComplex.homologyMap (augmentationMap K F) n) ≪≫
    (asIso (HomologicalComplex.homologyMap ((cechTotalIso G).hom ≫ totalFunctor.map ψ) n)).symm

end Nerve

/-! ### Constant diagrams on a cone -/

section Cone

variable (K : PreAbstractSimplicialComplex ι) (V : ModuleCat.{w} R)

/-- The cochain of degree `0` with the value `x` at every vertex. -/
noncomputable def constCochain :
    V →ₗ[R] Cochain ((Functor.const K.faces).obj V) :=
  degreeProj _ 0 ∘ₗ LinearMap.pi fun _ => LinearMap.id

variable {K V}

theorem constCochain_mem (x : V) : constCochain K V x ∈
    cochains ((Functor.const K.faces).obj V) 0 ⊓ ker (cobd _) :=
  degreeProj_section_mem (M := (Functor.const K.faces).obj V) ⟨fun _ => x, fun _ => rfl⟩

omit [LinearOrder ι] in
theorem constCochain_apply (x : V) {I : K.faces} (h : dim I.1 = 0) : constCochain K V x I = x :=
  degreeProj_apply h

omit [LinearOrder ι] in
theorem constCochain_apply_of_ne (x : V) {I : K.faces} (h : dim I.1 ≠ 0) :
    constCochain K V x I = 0 :=
  degreeProj_apply_of_ne h

/-- The insertion of the vertex `v` in the cochains with constant coefficients. -/
private noncomputable def constInsert (v : ι) :
    Module.End R (Cochain ((Functor.const K.faces).obj V)) :=
  insertVertex (a := v) fun _ _ => LinearMap.id

private theorem cobd_constInsert_add {v : ι} (hv : {v} ∈ K.faces)
    (h : ∀ I ∈ K.faces, insert v I ∈ K.faces) (z : Cochain ((Functor.const K.faces).obj V)) :
    cobd _ (constInsert v z) + constInsert v (cobd _ z) = z - constCochain K V (z ⟨{v}, hv⟩) := by
  have h1 (x : V) : constInsert v (constCochain K V x) = 0 := by
    funext I
    by_cases hI : v ∈ I.1
    · exact insertVertex_apply_of_mem _ hI
    · refine (insertVertex_apply _ hI (h I.1 I.2)).trans ?_
      rw [constCochain_apply_of_ne, map_zero, smul_zero, Pi.zero_apply]
      have := (K.isRelLowerSet_faces I.2).1.card_pos
      rw [dim, card_insert_of_notMem hI]
      omega
  set y := z - constCochain K V (z ⟨{v}, hv⟩) with hy
  have h2 : constInsert v z = constInsert v y := by rw [hy, map_sub, h1, sub_zero]
  have h3 : cobd _ z = cobd _ y := by
    rw [hy, map_sub, LinearMap.mem_ker.1 (constCochain_mem _).2, sub_zero]
  have h4 : y ⟨{v}, hv⟩ = 0 := by
    rw [hy, Pi.sub_apply, constCochain_apply _ (by simp [dim]), sub_self]
  rw [h2, h3]
  funext I
  refine (cobd_insertVertex_add (fun _ _ _ _ _ _ => rfl) y I (h I.1 I.2) fun i hi hi' => ?_).trans
    rfl
  have h5 : I.1.erase i = ∅ := by
    by_contra h
    exact hi' ((K.isRelLowerSet_faces I.2).2 (erase_subset i I.1) (ne_empty_iff_nonempty.1 h))
  rw [h5, insert_empty_eq, res_apply (I := ⟨{v}, hv⟩) (singleton_subset_iff.2
    (mem_insert_self v I.1)), h4, map_zero, map_zero]

variable {V : ModuleCat.{max v w} R}

variable (K V) in
/-- The morphism from `V` in degree zero to the cochains with coefficients in `V`. -/
noncomputable def constAugmentation :
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj V ⟶
      cechFunctor.obj ((Functor.const K.faces).obj V) :=
  HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom ((constCochain K V).codRestrict _ fun x => (constCochain_mem x).1))
      fun k hk => by
        rw [show (cechFunctor.obj ((Functor.const K.faces).obj V)).d 0 k = _ from
          gradedComplex_d (hDD := cobd_mul_self _) hk]
        exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (constCochain_mem x).2)

theorem constAugmentation_f : (constAugmentation K V).f 0 =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V).hom ≫
      ModuleCat.ofHom ((constCochain K V).codRestrict _ fun x => (constCochain_mem x).1) :=
  HomologicalComplex.mkHomFromSingle_f _ _

/-- **The cohomology of a cone.** Let `v` be a vertex of `K` such that `I ∪ {v}` is a face for every
face `I`, for example a vertex of the full simplex. Then the cohomology of a constant diagram on `K`
is the module `V` in degree zero. -/
theorem quasiIso_constAugmentation {v : ι} (hv : {v} ∈ K.faces)
    (h : ∀ I ∈ K.faces, insert v I ∈ K.faces) : QuasiIso (constAugmentation K V) := by
  let N := (Functor.const K.faces).obj V
  let ev : Cochain N →ₗ[R] V := LinearMap.proj (φ := fun I => N.obj I) ⟨{v}, hv⟩
  have hev {n : ℤ} (hn : n ≠ 0) (z : Cochain N) (hz : z ∈ cochains N n) : ev z = 0 :=
    mem_cochains_iff.1 hz _ (by simpa [dim] using hn.symm)
  let p : cechFunctor.obj N ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj V :=
    HomologicalComplex.mkHomToSingle (ModuleCat.ofHom (ev ∘ₗ (cochains N 0).subtype)) fun i hi => by
      rw [show (cechFunctor.obj N).d i 0 = _ from
        gradedComplex_d (hDD := cobd_mul_self _) hi]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => cobd_singleton hv x.1)
  have hp : p.f 0 = ModuleCat.ofHom (ev ∘ₗ (cochains N 0).subtype) ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V).inv :=
    HomologicalComplex.mkHomToSingle_f _ _
  let f : Module.End R (Cochain N) := constCochain K V ∘ₗ ev
  have hf : HasDegree (cochains N) (cochains N) 0 f := fun n z hz => by
    rw [add_zero]
    by_cases hn : n = 0
    · subst hn
      exact (constCochain_mem _).1
    · rw [LinearMap.comp_apply, hev hn z hz, map_zero]
      exact Submodule.zero_mem _
  have hh : f ∘ₗ cobd N = cobd N ∘ₗ f := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show ev (cobd N z) = 0 from cobd_singleton hv z, map_zero]
    exact (constCochain_mem _).2.symm
  have h1 : Homotopy (𝟙 _) (p ≫ constAugmentation K V) :=
    (gradedComplexHomotopy (D := cobd N) (D' := cobd N) (hDD := cobd_mul_self N)
      (hDD' := cobd_mul_self N) (hD := hasDegree_cobd) (hD' := hasDegree_cobd) (f := LinearMap.id)
      (hf := .id) (h := rfl) (f' := f) (hf' := hf) (hh := hh) (constInsert v)
      hasDegree_insertVertex
      (LinearMap.ext fun z => (cobd_constInsert_add hv h z).symm)).trans (Homotopy.ofEq (by
        ext n x
        by_cases hn : n = 0
        · subst hn
          have h2 : (p ≫ constAugmentation K V).f 0 =
              ModuleCat.ofHom (ev ∘ₗ (cochains N 0).subtype) ≫ ModuleCat.ofHom
                ((constCochain K V).codRestrict _ fun x => (constCochain_mem x).1) := by
            rw [HomologicalComplex.comp_f, hp, constAugmentation_f]
            exact (Category.assoc _ _ _).trans
              (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))
          exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) x).symm
        · have h2 : (p ≫ constAugmentation K V).f n = 0 := by
            rw [HomologicalComplex.comp_f, (HomologicalComplex.isZero_single_obj_X
              (ComplexShape.up ℤ) 0 V n hn).eq_of_tgt (p.f n) 0, Limits.zero_comp]
          refine Eq.trans ?_ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) x).symm
          exact Subtype.ext ((congrArg (constCochain K V) (hev hn x.1 x.2)).trans (map_zero _))))
  have h2 : constAugmentation K V ≫ p = 𝟙 _ := by
    refine HomologicalComplex.from_single_hom_ext ?_
    have h3 : ModuleCat.ofHom ((constCochain K V).codRestrict (cochains N 0)
        fun x => (constCochain_mem x).1) ≫ ModuleCat.ofHom (ev ∘ₗ (cochains N 0).subtype) = 𝟙 V :=
      ModuleCat.hom_ext (LinearMap.ext fun (x : V) =>
        show ev (constCochain K V x) = x from
          constCochain_apply (I := ⟨{v}, hv⟩) x (by simp [dim]))
    rw [HomologicalComplex.comp_f, hp, constAugmentation_f, HomologicalComplex.id_f]
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V
    exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e.inv) h3).trans (Category.id_comp _)))).trans e.hom_inv_id)
  exact (HomotopyEquiv.mk (constAugmentation K V) p (Homotopy.ofEq h2) h1.symm).quasiIso_hom

end Cone

/-! ### Functions on a cover -/

section Functions

variable {X : Type*} (U : ι → Set X) (A : Type*) [CommRing A] (N : Type*) [AddCommGroup N]
  [Module A N]

/-- The functions with values in `N` on the intersections `⋂ a ∈ I, U a`, with the restriction of
functions. The intersection for `I = ∅` is `X`. -/
def functionsDiagram : (Set.univ : Set (Finset ι)) ⥤ ModuleCat A where
  obj I := .of A ({x : X // ∀ a ∈ I.1, x ∈ U a} → N)
  map f := ModuleCat.ofHom (LinearMap.funLeft A N fun x => ⟨x.1, fun a ha => x.2 a (leOfHom f ha)⟩)

variable {U A N}

omit [LinearOrder ι] in
@[simp]
theorem functionsDiagram_map_apply {I J : (Set.univ : Set (Finset ι))} (f : I ⟶ J)
    (z : {x : X // ∀ a ∈ I.1, x ∈ U a} → N) (x : {x : X // ∀ a ∈ J.1, x ∈ U a}) :
    ((functionsDiagram U A N).map f).hom z x = z ⟨x.1, fun a ha => x.2 a (leOfHom f ha)⟩ :=
  rfl

open Classical in
variable (U N) in
/-- The multiplication by a function `f : X → A`, for functions on `U a ∩ ⋂ b ∈ I, U b`, and the
extension by zero to `⋂ b ∈ I, U b`. -/
noncomputable def mulExtend (f : X → A) (a : ι) (I : Finset ι) :
    ({x : X // ∀ b ∈ insert a I, x ∈ U b} → N) →ₗ[A] ({x : X // ∀ b ∈ I, x ∈ U b} → N) :=
  LinearMap.pi fun x => if h : x.1 ∈ U a then f x.1 •
    LinearMap.proj (φ := fun _ : {x : X // ∀ b ∈ insert a I, x ∈ U b} => N)
      ⟨x.1, fun b hb => (mem_insert.1 hb).elim (fun e => e ▸ h) (x.2 b)⟩ else 0

theorem mulExtend_apply (f : X → A) {a : ι} {I : Finset ι}
    (z : {x : X // ∀ b ∈ insert a I, x ∈ U b} → N) (x : {x : X // ∀ b ∈ I, x ∈ U b})
    (h : ∀ b ∈ insert a I, x.1 ∈ U b) : mulExtend U N f a I z x = f x.1 • z ⟨x.1, h⟩ := by
  rw [mulExtend, LinearMap.pi_apply, dite_eq_left (h a (mem_insert_self a I))]
  rfl

theorem mulExtend_apply_of_notMem (f : X → A) {a : ι} {I : Finset ι}
    (z : {x : X // ∀ b ∈ insert a I, x ∈ U b} → N) {x : {x : X // ∀ b ∈ I, x ∈ U b}}
    (h : x.1 ∉ U a) : mulExtend U N f a I z x = 0 := by
  rw [mulExtend, LinearMap.pi_apply, dite_eq_right h, LinearMap.zero_apply]

variable [Fintype ι] (N)

/-- **A partition of unity** `f a`, with `f a = 0` outside `U a` and `∑ a, f a = 1`, gives the
partition of unity on the diagram of the functions. -/
noncomputable def functionsFineStructure (f : ι → X → A) (h0 : ∀ a, ∀ x ∉ U a, f a x = 0)
    (h1 : ∀ x, ∑ a, f a x = 1) : FineStructure (functionsDiagram U A N) where
  ρ a I := mulExtend U N (f a) a I.1
  map_ρ a I J h z := funext fun x => by
    by_cases hx : x.1 ∈ U a
    · refine (mulExtend_apply (N := N) (I := I.1) (f a) z ⟨x.1, fun b hb => x.2 b (h hb)⟩
        fun b hb => (mem_insert.1 hb).elim (fun e => e ▸ hx) fun hb => x.2 b (h hb)).trans ?_
      exact (mulExtend_apply (I := J.1) (f a)
        (fun y => (z : {x : X // ∀ b ∈ insert a I.1, x ∈ U b} → N)
          ⟨y.1, fun b hb => y.2 b (insert_subset_insert a h hb)⟩) x fun b hb =>
            (mem_insert.1 hb).elim (fun e => e ▸ hx) (x.2 b)).symm
    · exact (mulExtend_apply_of_notMem (N := N) (I := I.1) (f a) z hx).trans
        (mulExtend_apply_of_notMem (N := N) (I := J.1) (f a) _ hx).symm
  sum_ρ I z := by
    refine funext fun x => (Finset.sum_apply x _ _).trans ?_
    have h2 (a : ι) : mulExtend U N (f a) a I.1 ((functionsDiagram U A N).map (homOfLE (show
        I ≤ ⟨insert a I.1, Set.mem_univ _⟩ from subset_insert a I.1)) z) x =
          f a x.1 • (z : {x : X // ∀ b ∈ I.1, x ∈ U b} → N) x := by
      by_cases h : x.1 ∈ U a
      · exact mulExtend_apply _ _ x fun b hb => (mem_insert.1 hb).elim (fun e => e ▸ h) (x.2 b)
      · rw [h0 a x.1 h, zero_smul]
        exact mulExtend_apply_of_notMem _ _ h
    refine (sum_congr rfl fun a _ => h2 a).trans ?_
    rw [← sum_smul, h1, one_smul]

/-- The value of the homotopy at a point `x` of `⋂ b ∈ I, U b`: the sum over the `a ∉ I` with
`x ∈ U a`. -/
theorem functionsFineStructure_homotopy_apply (f : ι → X → A) (h0 : ∀ a, ∀ x ∉ U a, f a x = 0)
    (h1 : ∀ x, ∑ a, f a x = 1) (z : Cochain (functionsDiagram U A N))
    (I : (Set.univ : Set (Finset ι))) (x : {x : X // ∀ b ∈ I.1, x ∈ U b}) :
    ((functionsFineStructure N f h0 h1).homotopy z I : {x : X // ∀ b ∈ I.1, x ∈ U b} → N) x =
      ∑ a ∈ I.1ᶜ, (-1 : ℤ) ^ pos a (insert a I.1) •
        mulExtend U N (f a) a I.1 (z ⟨insert a I.1, Set.mem_univ _⟩) x := by
  refine (congrFun (FineStructure.homotopy_apply _ z I) x).trans ?_
  exact Finset.sum_apply (M := fun _ : {x : X // ∀ b ∈ I.1, x ∈ U b} => N) x _ _

end Functions

end FaceDiagram
