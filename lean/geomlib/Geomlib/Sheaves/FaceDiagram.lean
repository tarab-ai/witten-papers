/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.GradedComplex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Diagrams of modules on a set of finite sets, and their cochain complex

Let `ι` be a linearly ordered set and `S` a set of finite subsets of `ι`, ordered by inclusion, that
contains with `I ⊆ L` every `J` with `I ⊆ J ⊆ L`. The main example are the faces of a simplicial
complex; other examples are the faces that do not lie in a subcomplex, and the set of all finite
subsets of `ι`, the empty set included. A diagram on `S` is a functor `M` from `S` to modules. Its
cochains are the families `m I ∈ M I`, with the coboundary
`(δ m) J = ∑ i ∈ J, ± m (J \ {i})|_J`.

## Main definitions

* `FaceDiagram.cobd M`: the coboundary, an endomorphism of the module `FaceDiagram.Cochain M`.
* `FaceDiagram.cochains M p`: the cochains with components only at the sets with `p + 1` elements.
* `FaceDiagram.cechFunctor`: the cochain complex of a diagram.
* `FaceDiagram.totalCobd M d`: the total differential `(-1) ^ dim I • d + δ` for a diagram of
  modules with a differential `d`.
* `FaceDiagram.totalFunctor`: the total complex of a diagram of cochain complexes.

## Main results

* `FaceDiagram.cobd_mul_self`: `δ ∘ δ = 0`.
* `FaceDiagram.shortExact_map_cechFunctor`: a short exact sequence of diagrams gives a short exact
  sequence of cochain complexes, and so a long exact sequence of the cohomology.
* `FaceDiagram.sectionsEquivHomology`: on a simplicial complex the cohomology in degree `0` is the
  module of the compatible families, that is, the limit of the diagram.
* `FaceDiagram.totalCobd_mul_self`: the square of the total differential is zero.
* `FaceDiagram.Triangle.acyclic_diagram`, `FaceDiagram.Triangle.homology_zero_diagram`,
  `FaceDiagram.Triangle.homology_one_diagram`: the boundary of a triangle, with the constant
  coefficients `ℚ` and with a twist by a number `t ≠ 1`.
-/

open CategoryTheory Finset LinearMap

universe w v u

/-! ### Simplicial complexes as order connected sets -/

/-- The faces of a simplicial complex are an order connected set of finite sets. -/
instance PreAbstractSimplicialComplex.ordConnected_faces {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) : K.faces.OrdConnected :=
  ⟨fun _ hI _ hJ _ hL => (K.isRelLowerSet_faces hJ).2 hL.2
    ((K.isRelLowerSet_faces hI).1.mono hL.1)⟩

namespace FaceDiagram

variable {ι : Type v} [LinearOrder ι]

/-! ### The sign -/

/-- The position of `i` in `J`: the number of the elements of `J` smaller than `i`. -/
def pos (i : ι) (J : Finset ι) : ℕ := #{j ∈ J | j < i}

theorem pos_erase_of_lt {i j : ι} {J : Finset ι} (hj : j ∈ J) (h : j < i) :
    pos i J = pos i (J.erase j) + 1 := by
  unfold pos
  rw [filter_erase, card_erase_add_one]
  simp [hj, h]

theorem pos_erase_of_le {i j : ι} {J : Finset ι} (h : i ≤ j) : pos i (J.erase j) = pos i J := by
  unfold pos
  rw [filter_erase, erase_eq_of_notMem]
  simp [h]

/-- The signs of the two ways to remove two elements are opposite. -/
theorem sign_erase {i j : ι} {J : Finset ι} (hi : i ∈ J) (hj : j ∈ J) (h : i ≠ j) :
    (-1 : ℤ) ^ pos i J * (-1) ^ pos j (J.erase i) =
      -((-1) ^ pos j J * (-1) ^ pos i (J.erase j)) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [pos_erase_of_lt hi h, pos_erase_of_le h.le]; ring
  · rw [pos_erase_of_lt hj h, pos_erase_of_le h.le]; ring

/-! ### The coboundary -/

variable {R : Type u} [Ring R] {S : Set (Finset ι)}

/-- The cochains of a diagram: families `m I ∈ M I`, for `I ∈ S`. -/
abbrev Cochain (M : S ⥤ ModuleCat.{w} R) : Type (max v w) := ∀ I : S, M.obj I

variable (M : S ⥤ ModuleCat.{w} R)

open Classical in
/-- The restriction of the component `m I` of a cochain to `J`. It is zero if `I` is not in `S` or
not contained in `J`. -/
noncomputable def res (I : Finset ι) (J : S) : Cochain M →ₗ[R] M.obj J :=
  if h : I ∈ S ∧ I ⊆ J then
    (M.map (homOfLE (show (⟨I, h.1⟩ : S) ≤ J from h.2))).hom ∘ₗ
      LinearMap.proj (φ := fun I : S => M.obj I) ⟨I, h.1⟩
  else 0

variable {M}

theorem res_apply {I J : S} (h : I ≤ J) (m : Cochain M) :
    res M I J m = M.map (homOfLE h) (m I) := by
  rw [res, dite_eq_left (show I.1 ∈ S ∧ I.1 ⊆ J.1 from ⟨I.2, h⟩)]
  rfl

theorem res_eq_zero {I : Finset ι} (J : S) (h : I ∉ S) : res M I J = 0 := by
  rw [res, dite_eq_right fun h' => h h'.1]

@[simp]
theorem res_self (J : S) (m : Cochain M) : res M J J m = m J := by
  rw [res_apply le_rfl]
  exact congrArg (fun f => f.hom (m J)) (M.map_id J)

/-- Restriction is transitive. -/
theorem map_res {I : Finset ι} {J L : S} (hI : I ⊆ J) (h : J ≤ L) (m : Cochain M) :
    M.map (homOfLE h) (res M I J m) = res M I L m := by
  by_cases hS : I ∈ S
  · rw [res_apply (I := ⟨I, hS⟩) hI, res_apply (I := ⟨I, hS⟩) (hI.trans h), ← ModuleCat.comp_apply,
      ← M.map_comp]
    rfl
  · rw [res_eq_zero J hS, res_eq_zero L hS, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

variable (M)

/-- **The coboundary** `(δ m) J = ∑ i ∈ J, (-1) ^ pos i J • m (J \ {i})|_J`. The sum runs over the
`i` with `J \ {i} ∈ S`. -/
noncomputable def cobd : Module.End R (Cochain M) :=
  LinearMap.pi fun J => ∑ i ∈ J.1, (-1 : ℤ) ^ pos i J • res M (J.1.erase i) J

variable {M}

theorem cobd_apply (m : Cochain M) (J : S) :
    cobd M m J = ∑ i ∈ J.1, (-1 : ℤ) ^ pos i J • res M (J.1.erase i) J m := by
  simp [cobd, LinearMap.sum_apply]

variable (M) in
/-- **The square of the coboundary is zero.** -/
theorem cobd_mul_self [S.OrdConnected] : cobd M * cobd M = 0 := by
  ext1 m
  funext J
  -- the components of the coboundary, restricted to `J`
  have h1 (i) (_ : i ∈ J.1) : res M (J.1.erase i) J (cobd M m) =
      ∑ j ∈ J.1.erase i, (-1 : ℤ) ^ pos j (J.1.erase i) • res M ((J.1.erase i).erase j) J m := by
    by_cases hS : J.1.erase i ∈ S
    · rw [res_apply (I := ⟨_, hS⟩) (erase_subset _ _), cobd_apply, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_zsmul, map_res (erase_subset _ _)]
    · rw [res_eq_zero J hS, LinearMap.zero_apply]
      refine (sum_eq_zero fun j _ => ?_).symm
      rw [res_eq_zero, LinearMap.zero_apply, smul_zero]
      exact fun h => hS (Set.OrdConnected.out ‹_› h J.2 ⟨erase_subset _ _, erase_subset _ _⟩)
  rw [mul_apply_eq_comp, cobd_apply, sum_congr rfl fun i hi => by rw [h1 i hi, smul_sum],
    sum_sigma']
  -- the pairs `(i, j)` and `(j, i)` cancel
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨i, j⟩ hx
    simp only [mem_sigma, mem_erase] at hx
    simp only [smul_smul]
    rw [sign_erase hx.1 hx.2.2 hx.2.1.symm, erase_right_comm, neg_smul, neg_add_cancel]
  · rintro ⟨i, j⟩ hx _ h
    simp only [mem_sigma, mem_erase] at hx
    exact hx.2.1 (by simpa using congrArg Sigma.fst h)
  · rintro ⟨i, j⟩ hx
    simp only [mem_sigma, mem_erase] at hx ⊢
    exact ⟨hx.2.2, hx.2.1.symm, hx.1⟩

/-! ### Morphisms of diagrams -/

section Map

variable {M' : S ⥤ ModuleCat.{w} R}

/-- The map of the cochains that a morphism of diagrams induces. -/
def cochainMap (f : M ⟶ M') : Cochain M →ₗ[R] Cochain M' :=
  LinearMap.pi fun I => (f.app I).hom ∘ₗ LinearMap.proj I

omit [LinearOrder ι] in
@[simp]
theorem cochainMap_apply (f : M ⟶ M') (m : Cochain M) (I : S) :
    cochainMap f m I = f.app I (m I) :=
  rfl

theorem res_cochainMap (f : M ⟶ M') (I : Finset ι) (J : S) (m : Cochain M) :
    res M' I J (cochainMap f m) = f.app J (res M I J m) := by
  by_cases h : I ∈ S ∧ I ⊆ J
  · rw [res_apply (I := ⟨I, h.1⟩) h.2, res_apply (I := ⟨I, h.1⟩) h.2, cochainMap_apply,
      ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, f.naturality]
  · rw [res, res, dite_eq_right h, dite_eq_right h, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero]

/-- The coboundary is natural. -/
theorem cochainMap_comp_cobd (f : M ⟶ M') : cochainMap f ∘ₗ cobd M = cobd M' ∘ₗ cochainMap f := by
  ext1 m
  funext J
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cochainMap_apply, cobd_apply, cobd_apply, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul, res_cochainMap]

end Map

/-! ### The cochain complex -/

/-- The dimension of the simplex with the set of vertices `I`. The empty set has the dimension
`-1`. -/
def dim (I : Finset ι) : ℤ := #I - 1

theorem dim_erase {i : ι} {J : Finset ι} (h : i ∈ J) : dim (J.erase i) + 1 = dim J := by
  have := card_erase_add_one h
  unfold dim
  omega

variable (M) in
/-- The cochains of degree `p`: the components at the sets of a dimension different from `p` are
zero. -/
def cochains (p : ℤ) : Submodule R (Cochain M) :=
  piGrading (fun I : S => dim I.1) (fun I => concentrated R (M.obj I)) p

omit [LinearOrder ι] in
theorem mem_cochains_iff {p : ℤ} {m : Cochain M} :
    m ∈ cochains M p ↔ ∀ I : S, dim I.1 ≠ p → m I = 0 := by
  rw [cochains, mem_piGrading_iff]
  refine forall_congr' fun I => mem_concentrated_iff.trans ?_
  rw [Ne, sub_eq_zero, eq_comm]

variable (M) in
/-- The part of degree `p` of a cochain. -/
def degreeProj (p : ℤ) : Module.End R (Cochain M) :=
  LinearMap.pi fun I => if dim I.1 = p then LinearMap.proj I else 0

omit [LinearOrder ι] in
theorem degreeProj_apply {p : ℤ} {m : Cochain M} {I : S} (h : dim I.1 = p) :
    degreeProj M p m I = m I := by
  simp [degreeProj, h]

omit [LinearOrder ι] in
theorem degreeProj_apply_of_ne {p : ℤ} {m : Cochain M} {I : S} (h : dim I.1 ≠ p) :
    degreeProj M p m I = 0 := by
  simp [degreeProj, h]

omit [LinearOrder ι] in
theorem degreeProj_mem (p : ℤ) (m : Cochain M) : degreeProj M p m ∈ cochains M p :=
  mem_cochains_iff.2 fun _ hI => degreeProj_apply_of_ne hI

/-- The coboundary has the degree `1`. -/
theorem hasDegree_cobd : HasDegree (cochains M) (cochains M) 1 (cobd M) := by
  intro p m hm
  rw [mem_cochains_iff] at hm ⊢
  intro J hJ
  rw [cobd_apply]
  refine sum_eq_zero fun i hi => ?_
  by_cases hS : J.1.erase i ∈ S
  · rw [res_apply (I := ⟨_, hS⟩) (erase_subset _ _), hm, map_zero, smul_zero]
    intro h
    exact hJ (by rw [← dim_erase hi, ← h])
  · rw [res_eq_zero J hS, LinearMap.zero_apply, smul_zero]

omit [LinearOrder ι] in
theorem hasDegree_cochainMap {M' : S ⥤ ModuleCat.{w} R} (f : M ⟶ M') :
    HasDegree (cochains M) (cochains M') 0 (cochainMap f) := by
  intro p m hm
  rw [add_zero, mem_cochains_iff]
  rw [mem_cochains_iff] at hm
  intro I hI
  rw [cochainMap_apply, hm I hI, map_zero]

variable [S.OrdConnected]

/-- **The cochain complex** of a diagram: in degree `p` the product of the modules `M I` over the
sets `I ∈ S` of dimension `p`, with the coboundary as differential. If `S` contains the empty set,
it has the term `M ∅` in degree `-1`. -/
noncomputable def cechFunctor :
    (S ⥤ ModuleCat.{w} R) ⥤ CochainComplex (ModuleCat.{max v w} R) ℤ where
  obj M := gradedComplex (cochains M) (cobd M) hasDegree_cobd (cobd_mul_self M)
  map f := gradedComplexMap (cochainMap f) (hasDegree_cochainMap f) (cochainMap_comp_cobd f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Exactness of the cochain complex in terms of cochains. -/
theorem exactAt_cechFunctor_iff {p : ℤ} : (cechFunctor.obj M).ExactAt p ↔
    ∀ m ∈ cochains M p, cobd M m = 0 → ∃ m' ∈ cochains M (p - 1), cobd M m' = m :=
  exactAt_gradedComplex_iff (hDD := cobd_mul_self M)

instance : (cechFunctor (S := S) (R := R)).Additive where
  map_add {M M'} f g := by
    ext p m
    rfl

/-- **Short exact sequences.** The cochain complexes of a short exact sequence of diagrams form a
short exact sequence of complexes. The long exact sequence of the cohomology follows by
`CategoryTheory.ShortComplex.ShortExact.homology_exact₁` and the two similar theorems. -/
theorem shortExact_map_cechFunctor {X : ShortComplex (S ⥤ ModuleCat.{w} R)} (hX : X.ShortExact) :
    (X.map cechFunctor).ShortExact := by
  have h (I : S) : (X.map ((evaluation S (ModuleCat.{w} R)).obj I)).ShortExact :=
    hX.map_of_exact _
  have h0 (I : S) : X.f.app I ≫ X.g.app I = 0 :=
    (X.map ((evaluation S (ModuleCat.{w} R)).obj I)).zero
  have hf (I : S) (x : X.X₁.obj I) (hx : X.f.app I x = 0) : x = 0 :=
    (h I).moduleCat_injective_f (hx.trans (map_zero _).symm)
  have hfg (I : S) (x : X.X₂.obj I) (hx : X.g.app I x = 0) : ∃ y, X.f.app I y = x :=
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h I).exact x).1 hx
  have hg (I : S) (x : X.X₃.obj I) : ∃ y, X.g.app I y = x := (h I).moduleCat_surjective_g x
  refine shortExact_gradedComplex (h := cochainMap_comp_cobd X.f) (h' := cochainMap_comp_cobd X.g)
    (fun p m _ => ?_) (fun p m _ hm => ?_) (fun p m hm hm0 => ?_)
    fun p m hm => ?_
  · funext I
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h0 I)) (m I)
  · funext I
    exact hf I _ (congrFun hm I)
  · choose y hy using fun I => hfg I (m I) (congrFun hm0 I)
    refine ⟨y, mem_cochains_iff.2 fun I hI => hf I _ ?_, funext hy⟩
    rw [hy, mem_cochains_iff.1 hm I hI]
  · classical
    choose y hy using fun I => hg I (m I)
    refine ⟨fun I => if dim I.1 = p then y I else 0, mem_cochains_iff.2 fun I hI =>
      ite_eq_right hI, funext fun I => ?_⟩
    rw [cochainMap_apply]
    split_ifs with hI
    · exact hy I
    · rw [map_zero, mem_cochains_iff.1 hm I hI]

/-! ### The cohomology in degree zero -/

section Zero

variable {K : PreAbstractSimplicialComplex ι} {M : K.faces ⥤ ModuleCat.{w} R}

omit [LinearOrder ι] in
private theorem mem_faces_of_subset {I J : Finset ι} (hJ : J ∈ K.faces) (h : I ⊆ J)
    (hI : I.Nonempty) : I ∈ K.faces :=
  (K.isRelLowerSet_faces hJ).2 h hI

/-- The coboundary at an edge with the vertices `i < j`. -/
theorem cobd_apply_pair {S : Set (Finset ι)} {M : S ⥤ ModuleCat.{w} R} (m : Cochain M) {i j : ι}
    (h : i < j) (E : S) (hE : E.1 = {i, j}) : cobd M m E = res M {j} E m - res M {i} E m := by
  have h1 : pos i {i, j} = 0 := by simp [pos, filter_insert, filter_singleton, h.le]
  have h2 : pos j {i, j} = 1 := by simp [pos, filter_insert, filter_singleton, h]
  have h3 : ({i, j} : Finset ι).erase i = {j} := by
    rw [erase_insert (by simpa using h.ne)]
  have h4 : ({i, j} : Finset ι).erase j = {i} := by
    rw [pair_comm, erase_insert (by simpa using h.ne')]
  rw [cobd_apply, hE, sum_pair h.ne, h1, h2, h3, h4]
  simp [sub_eq_add_neg]

/-- The restrictions of a cocycle of degree `0` from two vertices of a face to this face agree. -/
theorem res_singleton_eq {m : Cochain M} (hm : cobd M m = 0) {J : K.faces} {i j : ι}
    (hi : i ∈ J.1) (hj : j ∈ J.1) : res M {i} J m = res M {j} J m := by
  wlog h : i < j generalizing i j
  · rcases (not_lt.1 h).lt_or_eq with h | h
    · exact (this hj hi h).symm
    · rw [h]
  have hE : ({i, j} : Finset ι) ⊆ J.1 := insert_subset hi (singleton_subset_iff.2 hj)
  let E : K.faces := ⟨{i, j}, mem_faces_of_subset J.2 hE (insert_nonempty _ _)⟩
  have h1 := (cobd_apply_pair m h E rfl).symm.trans (congrFun hm E)
  have h2 := congrArg (M.map (homOfLE (show E ≤ J from hE))) (sub_eq_zero.1 h1)
  rw [map_res (by simp [E]), map_res (by simp [E])] at h2
  exact h2.symm

omit [LinearOrder ι] in
private theorem dim_eq_zero_iff {I : Finset ι} : dim I = 0 ↔ #I = 1 := by
  unfold dim
  omega

omit [LinearOrder ι] in
private theorem map_section (s : ModuleCat.sectionsSubmodule M) {I J : K.faces} (h : I ≤ J) :
    M.map (homOfLE h) (s.1 I) = s.1 J :=
  s.2 (homOfLE h)

omit [LinearOrder ι] in
private theorem singleton_mem_faces {J : K.faces} {i : ι} (hi : i ∈ J.1) : {i} ∈ K.faces :=
  mem_faces_of_subset J.2 (singleton_subset_iff.2 hi) (singleton_nonempty i)

private theorem res_degreeProj_section (s : ModuleCat.sectionsSubmodule M) {J : K.faces} {i : ι}
    (hi : i ∈ J.1) : res M {i} J (degreeProj M 0 s.1) = s.1 J := by
  rw [res_apply (I := ⟨{i}, singleton_mem_faces hi⟩) (singleton_subset_iff.2 hi),
    degreeProj_apply (dim_eq_zero_iff.2 (card_singleton i))]
  exact map_section s _

/-- The components of a compatible family at the vertices are a cocycle of degree `0`. -/
theorem degreeProj_section_mem (s : ModuleCat.sectionsSubmodule M) :
    degreeProj M 0 s.1 ∈ cochains M 0 ⊓ ker (cobd M) := by
  refine ⟨degreeProj_mem 0 _, funext fun J => ?_⟩
  by_cases hJ : dim J.1 = 1
  · obtain ⟨i, j, hij, hE⟩ := card_eq_two.1 (show #J.1 = 2 by unfold dim at hJ; omega)
    wlog h : i < j generalizing i j
    · exact this j i hij.symm (hE.trans (pair_comm i j)) (hij.lt_or_gt.resolve_left h)
    rw [cobd_apply_pair _ h J hE, res_degreeProj_section s (by simp [hE]),
      res_degreeProj_section s (by simp [hE]), sub_self]
    rfl
  · exact mem_cochains_iff.1 (hasDegree_cobd 0 _ (degreeProj_mem 0 _)) J hJ

/-- A compatible family is given by its components at the vertices, which are an arbitrary cocycle
of degree `0`. -/
noncomputable def sectionsEquiv :
    ModuleCat.sectionsSubmodule M ≃ₗ[R] ↥(cochains M 0 ⊓ ker (cobd M)) :=
  LinearEquiv.ofBijective
    ((degreeProj M 0 ∘ₗ (ModuleCat.sectionsSubmodule M).subtype).codRestrict _
      degreeProj_section_mem) <| by
    have hne (J : K.faces) : J.1.Nonempty := (K.isRelLowerSet_faces J.2).1
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun s hs => Subtype.ext (funext fun J => ?_)
      obtain ⟨i, hi⟩ := hne J
      have h1 : degreeProj M 0 s.1 = 0 := congrArg Subtype.val hs
      rw [← res_degreeProj_section s hi, h1, map_zero]
      rfl
    · rintro ⟨m, h0, hm⟩
      choose v hv using hne
      refine ⟨⟨fun J => res M {v J} J m, fun {I J} f => ?_⟩, Subtype.ext (funext fun J => ?_)⟩
      · exact (map_res (singleton_subset_iff.2 (hv I)) (leOfHom f) m).trans
          (res_singleton_eq hm (leOfHom f (hv I)) (hv J))
      · by_cases hJ : dim J.1 = 0
        · obtain ⟨i, hi⟩ := card_eq_one.1 (dim_eq_zero_iff.1 hJ)
          have h1 : v J = i := by simpa [hi] using hv J
          refine (degreeProj_apply hJ).trans ?_
          change res M {v J} J m = m J
          rw [h1, ← hi, res_self]
        · exact (degreeProj_apply_of_ne hJ).trans (mem_cochains_iff.1 h0 J hJ).symm

theorem sectionsEquiv_apply (s : ModuleCat.sectionsSubmodule M) :
    (sectionsEquiv s : Cochain M) = degreeProj M 0 s.1 :=
  rfl

/-- **The cohomology in degree `0`** of a diagram on a simplicial complex is the module of the
compatible families, which is the limit of the diagram, see `ModuleCat.limitConeIsLimit`. -/
noncomputable def sectionsEquivHomology :
    ModuleCat.sectionsSubmodule M ≃ₗ[R] (cechFunctor.obj M).homology 0 :=
  sectionsEquiv ≪≫ₗ LinearEquiv.ofBijective (gradedComplexClass (hDD := cobd_mul_self M) 0) (by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, surjective_gradedComplexClass⟩
    obtain ⟨y, hy, hyx⟩ := gradedComplexClass_eq_zero_iff.1 hx
    have h1 : y = 0 := funext fun I => mem_cochains_iff.1 hy I <| by
      have := (K.isRelLowerSet_faces I.2).1.card_pos
      unfold dim
      omega
    exact Subtype.ext (by rw [← hyx, h1, map_zero]; rfl))

end Zero

/-! ### Diagrams of modules with a differential -/

section Total

variable (M) in
/-- The sign `(-1) ^ dim I` on the component `I` of a cochain. -/
def dimSign : Module.End R (Cochain M) :=
  LinearMap.pi fun I => (-1 : ℤ) ^ (#I.1 + 1) • LinearMap.proj I

omit [LinearOrder ι] [S.OrdConnected] in
@[simp]
theorem dimSign_apply (m : Cochain M) (I : S) : dimSign M m I = (-1 : ℤ) ^ (#I.1 + 1) • m I :=
  rfl

omit [LinearOrder ι] [S.OrdConnected] in
theorem dimSign_mul_self : dimSign M * dimSign M = 1 := by
  ext1 m
  funext I
  rw [mul_apply_eq_comp, dimSign_apply, dimSign_apply, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul]
  rfl

omit [LinearOrder ι] [S.OrdConnected] in
theorem dimSign_mul_cochainMap (d : M ⟶ M) :
    dimSign M * cochainMap d = cochainMap d * dimSign M := by
  ext1 m
  funext I
  simp [mul_apply_eq_comp]

omit [S.OrdConnected] in
/-- The coboundary changes the sign. -/
theorem dimSign_mul_cobd : dimSign M * cobd M = -(cobd M * dimSign M) := by
  ext1 m
  funext J
  rw [mul_apply_eq_comp, dimSign_apply, LinearMap.neg_apply, mul_apply_eq_comp, Pi.neg_apply,
    cobd_apply, cobd_apply, smul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases hS : J.1.erase i ∈ S
  · rw [res_apply (I := ⟨_, hS⟩) (erase_subset _ _), res_apply (I := ⟨_, hS⟩) (erase_subset _ _),
      dimSign_apply, map_zsmul, smul_comm, ← card_erase_add_one hi, pow_succ, ← smul_neg]
    simp
  · simp [res_eq_zero J hS]

variable (M) in
/-- The differential `(-1) ^ dim I • d + δ` of the total complex of a diagram `M` of modules with a
differential `d`. -/
noncomputable def totalCobd (d : M ⟶ M) : Module.End R (Cochain M) :=
  dimSign M * cochainMap d + cobd M

omit [S.OrdConnected] in
theorem totalCobd_apply (d : M ⟶ M) (m : Cochain M) (J : S) : totalCobd M d m J =
    (-1 : ℤ) ^ (#J.1 + 1) • d.app J (m J) +
      ∑ i ∈ J.1, (-1 : ℤ) ^ pos i J • res M (J.1.erase i) J m := by
  rw [← cobd_apply]
  rfl

omit [S.OrdConnected] in
/-- The total differential is natural. -/
theorem cochainMap_comp_totalCobd {M' : S ⥤ ModuleCat.{w} R} {d : M ⟶ M} {d' : M' ⟶ M'}
    (f : M ⟶ M') (h : d ≫ f = f ≫ d') :
    cochainMap f ∘ₗ totalCobd M d = totalCobd M' d' ∘ₗ cochainMap f := by
  rw [totalCobd, totalCobd, LinearMap.comp_add, LinearMap.add_comp, cochainMap_comp_cobd]
  congr 1
  ext1 m
  funext I
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app h I)) (m I)
  refine (map_zsmul (f.app I).hom _ _).trans ?_
  exact congrArg _ h1

/-- **The square of the total differential is zero.** -/
theorem totalCobd_mul_self {d : M ⟶ M} (hd : d ≫ d = 0) : totalCobd M d * totalCobd M d = 0 := by
  have h1 : cochainMap d * cochainMap d = 0 := by
    ext1 m
    funext I
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app hd I)) (m I)
  have h2 : cochainMap d * cobd M = cobd M * cochainMap d := cochainMap_comp_cobd d
  calc totalCobd M d * totalCobd M d
      = dimSign M * (cochainMap d * dimSign M) * cochainMap d + dimSign M * (cochainMap d * cobd M)
          + cobd M * (dimSign M * cochainMap d) + cobd M * cobd M := by
        rw [totalCobd]; noncomm_ring
    _ = dimSign M * dimSign M * (cochainMap d * cochainMap d) + (dimSign M * cobd M
          + cobd M * dimSign M) * cochainMap d + cobd M * cobd M := by
        rw [← dimSign_mul_cochainMap, h2]; noncomm_ring
    _ = 0 := by
        rw [h1, dimSign_mul_cobd, neg_add_cancel, cobd_mul_self, mul_zero, zero_mul, add_zero,
          add_zero]

omit [S.OrdConnected] in
/-- Let every `M I` be graded, let the restrictions have the degree `0`, and let `d` have the degree
`1`. Then the total differential has the degree `1` for the grading of the cochains in which the
degree of `x ∈ M I` is the sum of the degree of `x` and the dimension of `I`. -/
theorem hasDegree_totalCobd {d : M ⟶ M} {𝒯 : ∀ I : S, ℤ → Submodule R (M.obj I)}
    (h𝒯 : ∀ {I J : S} (h : I ≤ J) (q : ℤ), ∀ x ∈ 𝒯 I q, M.map (homOfLE h) x ∈ 𝒯 J q)
    (hd : ∀ I, HasDegree (𝒯 I) (𝒯 I) 1 (d.app I).hom) :
    HasDegree (piGrading (fun I : S => dim I.1) 𝒯) (piGrading (fun I : S => dim I.1) 𝒯) 1
      (totalCobd M d) := by
  intro n m hm
  rw [mem_piGrading_iff] at hm ⊢
  intro J
  refine Submodule.add_mem _ ?_ ?_
  · rw [mul_apply_eq_comp, dimSign_apply]
    refine zsmul_mem ?_ _
    exact (hd J).apply_mem (by ring) (hm J)
  · rw [cobd_apply]
    refine Submodule.sum_mem _ fun i hi => zsmul_mem ?_ _
    by_cases hS : J.1.erase i ∈ S
    · rw [res_apply (I := ⟨_, hS⟩) (erase_subset _ _)]
      refine h𝒯 _ _ _ ?_
      have h1 := hm ⟨_, hS⟩
      rwa [show n - dim (J.1.erase i) = n + 1 - dim J.1 by rw [← dim_erase hi]; ring] at h1
    · rw [res_eq_zero J hS, LinearMap.zero_apply]
      exact Submodule.zero_mem _

end Total

/-! ### Diagrams of cochain complexes -/

section Complexes

/-- The product of the terms of a cochain complex. -/
def prodFunctor : CochainComplex (ModuleCat.{w} R) ℤ ⥤ ModuleCat.{w} R where
  obj C := .of R (∀ q, C.X q)
  map f := ModuleCat.ofHom (LinearMap.pi fun q => (f.f q).hom ∘ₗ LinearMap.proj q)

theorem prodFunctor_map_apply {C C' : CochainComplex (ModuleCat.{w} R) ℤ} (f : C ⟶ C')
    (x : ∀ q, C.X q) (q : ℤ) :
    (prodFunctor.map f x : ∀ q, C'.X q) q = f.f q (x q) :=
  rfl

/-- The differential on the product of the terms of a cochain complex. -/
def prodD : (prodFunctor : CochainComplex (ModuleCat.{w} R) ℤ ⥤ _) ⟶ prodFunctor where
  app C := ModuleCat.ofHom
    (LinearMap.pi fun q => (C.d (q - 1) q).hom ∘ₗ LinearMap.proj (φ := fun q => C.X q) (q - 1))
  naturality C C' f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : ∀ q, C.X q) => funext fun q => ?_)
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm (q - 1) q)) (x (q - 1))

theorem prodD_app_apply (C : CochainComplex (ModuleCat.{w} R) ℤ) (x : ∀ q, C.X q) (q : ℤ) :
    (prodD.app C x : ∀ q, C.X q) q = C.d (q - 1) q (x (q - 1)) :=
  rfl

theorem prodD_comp_prodD :
    (prodD : (prodFunctor : CochainComplex (ModuleCat.{w} R) ℤ ⥤ _) ⟶ _) ≫ prodD = 0 := by
  ext C (x : ∀ q, C.X q)
  funext q
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.d_comp_d (q - 1 - 1) (q - 1) q))
    (x (q - 1 - 1))

/-- The part of degree `q` of the product of the terms of a cochain complex: the components in the
degrees different from `q` are zero. -/
def prodGrading (C : CochainComplex (ModuleCat.{w} R) ℤ) (q : ℤ) :
    Submodule R (prodFunctor.obj C) :=
  piGrading id (fun q' => concentrated R (C.X q')) q

theorem mem_prodGrading_iff {C : CochainComplex (ModuleCat.{w} R) ℤ} {q : ℤ} {x : ∀ q, C.X q} :
    x ∈ prodGrading C q ↔ ∀ q', q' ≠ q → x q' = 0 := by
  refine mem_piGrading_iff.trans (forall_congr' fun q' => mem_concentrated_iff.trans ?_)
  rw [Ne, sub_eq_zero, eq_comm]
  rfl

theorem hasDegree_prodD (C : CochainComplex (ModuleCat.{w} R) ℤ) :
    HasDegree (prodGrading C) (prodGrading C) 1 (prodD.app C).hom := by
  intro q (x : ∀ q, C.X q) hx
  refine mem_prodGrading_iff.2 fun q' hq => ?_
  have h1 : x (q' - 1) = 0 := mem_prodGrading_iff.1 hx _ (by omega)
  rw [← map_zero (C.d (q' - 1) q').hom, ← h1]
  rfl

theorem hasDegree_prodFunctor_map {C C' : CochainComplex (ModuleCat.{w} R) ℤ} (f : C ⟶ C') :
    HasDegree (prodGrading C) (prodGrading C') 0 (prodFunctor.map f).hom := by
  intro q (x : ∀ q, C.X q) hx
  rw [add_zero]
  refine mem_prodGrading_iff.2 fun q' hq => ?_
  rw [← map_zero (f.f q').hom, ← mem_prodGrading_iff.1 hx q' hq]
  rfl

/-- The part of degree `q` of the product of the terms is the term of degree `q`. -/
noncomputable def prodGradingEquiv (C : CochainComplex (ModuleCat.{w} R) ℤ) (q : ℤ) :
    prodGrading C q ≃ₗ[R] C.X q :=
  LinearEquiv.ofBijective
    (LinearMap.proj (φ := fun q => C.X q) q ∘ₗ (prodGrading C q).subtype) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x (hx : (x.1 : ∀ q, C.X q) q = 0) => ?_
      refine Subtype.ext (funext fun q' => ?_)
      by_cases h : q' = q
      · rw [h, hx]
        rfl
      · exact mem_prodGrading_iff.1 x.2 q' h
    · intro y
      exact ⟨⟨Pi.single q y, mem_prodGrading_iff.2 fun q' h => Pi.single_eq_of_ne h _⟩,
        Pi.single_eq_same _ _⟩

/-- The product of the terms with its grading and its differential gives back the complex. -/
noncomputable def prodComplexIso (C : CochainComplex (ModuleCat.{w} R) ℤ) :
    gradedComplex (prodGrading C) (prodD.app C).hom (hasDegree_prodD C)
      (congrArg ModuleCat.Hom.hom (NatTrans.congr_app prodD_comp_prodD C)) ≅ C :=
  HomologicalComplex.Hom.isoOfComponents (fun q => (prodGradingEquiv C q).toModuleIso) <| by
    intro i j hij
    obtain rfl : i = j - 1 := eq_sub_of_add_eq hij
    rw [gradedComplex_d hij]
    rfl

/-- The grading of the cochains of a diagram `F` of complexes: the component in `(F I)^q` has the
degree `q + dim I`. -/
def totalGrading (F : S ⥤ CochainComplex (ModuleCat.{w} R) ℤ) :
    ℤ → Submodule R (Cochain (F ⋙ prodFunctor)) :=
  piGrading (fun I : S => dim I.1) fun I => prodGrading (F.obj I)

omit [LinearOrder ι] [S.OrdConnected] in
theorem mem_totalGrading_iff {F : S ⥤ CochainComplex (ModuleCat.{w} R) ℤ} {n : ℤ}
    {m : ∀ (I : S) (q : ℤ), (F.obj I).X q} :
    m ∈ totalGrading F n ↔ ∀ (I : S) (q : ℤ), q + dim I.1 ≠ n → m I q = 0 := by
  refine mem_piGrading_iff.trans (forall_congr' fun I => mem_prodGrading_iff.trans ?_)
  simp only [ne_eq, eq_sub_iff_add_eq]

omit [S.OrdConnected] in
theorem hasDegree_totalCobd_prodD (F : S ⥤ CochainComplex (ModuleCat.{w} R) ℤ) :
    HasDegree (totalGrading F) (totalGrading F) 1
      (totalCobd (F ⋙ prodFunctor) (Functor.whiskerLeft F prodD)) :=
  hasDegree_totalCobd (M := F ⋙ prodFunctor)
    (fun h q _ hx => (hasDegree_prodFunctor_map (F.map (homOfLE h))).apply_mem (add_zero q) hx)
    fun I => hasDegree_prodD (F.obj I)

omit [LinearOrder ι] [S.OrdConnected] in
theorem hasDegree_cochainMap_prodFunctor {F F' : S ⥤ CochainComplex (ModuleCat.{w} R) ℤ}
    (f : F ⟶ F') : HasDegree (totalGrading F) (totalGrading F') 0
      (cochainMap (Functor.whiskerRight f prodFunctor)) := by
  intro n m hm
  rw [add_zero]
  exact mem_piGrading_iff.2 fun I =>
    (hasDegree_prodFunctor_map (f.app I)).apply_mem (add_zero _) (mem_piGrading_iff.1 hm I)

theorem totalCobd_prodD_mul_self (F : S ⥤ CochainComplex (ModuleCat.{w} R) ℤ) :
    totalCobd (F ⋙ prodFunctor) (Functor.whiskerLeft F prodD) *
      totalCobd (F ⋙ prodFunctor) (Functor.whiskerLeft F prodD) = 0 :=
  totalCobd_mul_self (by rw [← Functor.whiskerLeft_comp, prodD_comp_prodD]; rfl)

omit [S.OrdConnected] in
theorem cochainMap_comp_totalCobd_prodD {F F' : S ⥤ CochainComplex (ModuleCat.{w} R) ℤ}
    (f : F ⟶ F') : cochainMap (Functor.whiskerRight f prodFunctor) ∘ₗ
      totalCobd (F ⋙ prodFunctor) (Functor.whiskerLeft F prodD) =
        totalCobd (F' ⋙ prodFunctor) (Functor.whiskerLeft F' prodD) ∘ₗ
          cochainMap (Functor.whiskerRight f prodFunctor) :=
  cochainMap_comp_totalCobd _ (by
    ext1
    funext I
    exact (prodD.naturality (f.app I)).symm)

/-- **The total complex** of a diagram `F` of cochain complexes of modules: in degree `n` the
product of the modules `(F I)^q` over the `I ∈ S` and `q` with `q + dim I = n`, with the
differential `(-1) ^ dim I • d + δ`. If `S` is the set of the faces of a simplicial complex, this is
`RΓ(S; F)`. If `S` contains the empty set, whose dimension is `-1`, it is the augmented complex, in
which `F ∅` is mapped to the complexes at the vertices. For example it is exact for a constant
diagram on all subsets of a finite nonempty set, see `FaceDiagram.acyclic_const`. The case of
modules in degree zero is `FaceDiagram.cechFunctor`, see `FaceDiagram.cechTotalIso`. -/
noncomputable def totalFunctor : (S ⥤ CochainComplex (ModuleCat.{w} R) ℤ) ⥤
    CochainComplex (ModuleCat.{max v w} R) ℤ where
  obj F := gradedComplex (totalGrading F)
    (totalCobd (F ⋙ prodFunctor) (Functor.whiskerLeft F prodD)) (hasDegree_totalCobd_prodD F)
    (totalCobd_prodD_mul_self F)
  map f := gradedComplexMap (cochainMap (Functor.whiskerRight f prodFunctor))
    (hasDegree_cochainMap_prodFunctor f) (cochainMap_comp_totalCobd_prodD f)
  map_id _ := rfl
  map_comp _ _ := rfl

end Complexes

/-! ### The boundary of a triangle -/

namespace Triangle

/-- The boundary of the triangle with the vertices `0`, `1`, `2`. -/
def boundary : PreAbstractSimplicialComplex (Fin 3) where
  faces := {I | I.Nonempty ∧ I ≠ univ}
  isRelLowerSet_faces _ hI := ⟨hI.1, fun _ hJ h =>
    ⟨h, fun hu => hI.2 (univ_subset_iff.1 (hu ▸ hJ))⟩⟩

/-- The vertex `i`. -/
def vertex (i : Fin 3) : boundary.faces :=
  ⟨{i}, singleton_nonempty i, by revert i; decide⟩

/-- The edge opposite to the vertex `i`. -/
def edge (i : Fin 3) : boundary.faces :=
  ⟨{i}ᶜ, by revert i; decide, by revert i; decide⟩

theorem eq_vertex_or_edge (J : boundary.faces) : (∃ i, J = vertex i) ∨ ∃ i, J = edge i := by
  obtain ⟨J, h1, h2⟩ := J
  have h : ∀ J : Finset (Fin 3), J.Nonempty → J ≠ univ → (∃ i, J = {i}) ∨ ∃ i, J = {i}ᶜ := by
    decide
  exact (h J h1 h2).imp (fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩) fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩

/-- The number `t` for the vertex `0` and the edge with the vertices `0` and `2`, and `1` for the
other pairs of faces. -/
def weight (t : ℚ) (I J : Finset (Fin 3)) : ℚ :=
  if I = {0} ∧ J = {0, 2} then t else 1

theorem weight_mul_weight (t : ℚ) {I J L : boundary.faces} (h : I ≤ J) (h' : J ≤ L) :
    weight t I J * weight t J L = weight t I L := by
  have h1 : ({0} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have h2 : ∀ J : Finset (Fin 3), J.Nonempty → {0} ⊆ J → J ⊆ {0, 2} → J = {0} ∨ J = {0, 2} := by
    decide
  have h3 : ∀ L : Finset (Fin 3), L ≠ univ → {0, 2} ⊆ L → L = {0, 2} := by decide
  have h4 : J.1 = {0} → I.1 = {0} := fun hJ =>
    (subset_singleton_iff.1 (hJ ▸ h)).resolve_left I.2.1.ne_empty
  have h5 : J.1 = {0, 2} → L.1 = {0, 2} := fun hJ => h3 L L.2.2 (hJ ▸ h')
  unfold weight
  by_cases hI : I.1 = {0} <;> by_cases hL : L.1 = {0, 2}
  · rcases h2 J J.2.1 (hI ▸ h) (hL ▸ h') with hJ | hJ <;> simp [hI, hJ, hL, h1, h1.symm]
  · have hJ : J.1 ≠ {0, 2} := fun hJ => hL (h5 hJ)
    simp [hL, hJ]
  · have hJ : J.1 ≠ {0} := fun hJ => hI (h4 hJ)
    simp [hI, hJ]
  · simp [hI, hL]

/-- The diagram on the boundary of the triangle with `ℚ` at every face, in which the restriction
from the vertex `0` to the edge with the vertices `0` and `2` is the multiplication by `t`, and the
other restrictions are the identity. -/
def diagram (t : ℚ) : boundary.faces ⥤ ModuleCat.{0} ℚ where
  obj _ := .of ℚ ℚ
  map {I J} _ := ModuleCat.ofHom (weight t I J • LinearMap.id)
  map_id I := by
    have h : weight t I I = 1 := by
      have h1 := weight_mul_weight t (le_refl I) (le_refl I)
      unfold weight at h1 ⊢
      split_ifs at h1 ⊢ with h2
      · exact absurd (h2.1.symm.trans h2.2) (by decide)
      · rfl
    rw [h, one_smul]
    rfl
  map_comp {I J L} f f' := by
    rw [← weight_mul_weight t (leOfHom f) (leOfHom f')]
    ext
    simp [mul_comm]

variable {t : ℚ}

private theorem cobd_edge (m : ∀ _ : boundary.faces, ℚ) {i j l : Fin 3} (h : i < j)
    (hl : (edge l).1 = {i, j}) : (cobd (diagram t) m (edge l) : ℚ) =
      weight t {j} (edge l) * m (vertex j) - weight t {i} (edge l) * m (vertex i) := by
  have h1 {k : Fin 3} (hk : k ∈ (edge l).1) :
      (res (diagram t) {k} (edge l) m : ℚ) = weight t {k} (edge l) * m (vertex k) :=
    res_apply (M := diagram t) (I := vertex k) (singleton_subset_iff.2 hk) m
  exact (cobd_apply_pair (M := diagram t) m h _ hl).trans
    (congrArg₂ (fun a b : ℚ => a - b) (h1 (by simp [hl])) (h1 (by simp [hl])))

/-- The coboundary has the matrix `[[-1, 1, 0], [-t, 0, 1], [0, -1, 1]]`. The rows are the edges
`{0, 1}`, `{0, 2}`, `{1, 2}`. -/
theorem cobd_diagram (m : ∀ _ : boundary.faces, ℚ) :
    (cobd (diagram t) m (edge 2) : ℚ) = m (vertex 1) - m (vertex 0) ∧
      (cobd (diagram t) m (edge 1) : ℚ) = m (vertex 2) - t * m (vertex 0) ∧
        (cobd (diagram t) m (edge 0) : ℚ) = m (vertex 2) - m (vertex 1) := by
  have h2 : (edge 2).1 = {0, 1} := by decide
  have h1 : (edge 1).1 = {0, 2} := by decide
  have h0 : (edge 0).1 = {1, 2} := by decide
  have h (i : Fin 3) (J : Finset (Fin 3)) (h : ¬(({i} : Finset (Fin 3)) = {0} ∧ J = {0, 2})) :
      weight t {i} J = 1 := ite_eq_right h
  have h' : weight t {0} {0, 2} = t := ite_eq_left ⟨rfl, rfl⟩
  refine ⟨(cobd_edge m (by decide) h2).trans ?_, (cobd_edge m (by decide) h1).trans ?_,
    (cobd_edge m (by decide) h0).trans ?_⟩
  · rw [h2, h 1 _ (by decide), h 0 _ (by decide), one_mul, one_mul]
  · rw [h1, h 2 _ (by decide), h', one_mul]
  · rw [h0, h 2 _ (by decide), h 1 _ (by decide), one_mul, one_mul]

private theorem dim_vertex (i : Fin 3) : dim (vertex i).1 = 0 := by simp [dim, vertex]

private theorem dim_edge (i : Fin 3) : dim (edge i).1 = 1 := by
  revert i; decide

/-- The cochain of degree `0` with given values at the vertices. -/
def ofVertices (y : Fin 3 → ℚ) (J : boundary.faces) : ℚ := ∑ i, if J = vertex i then y i else 0

theorem ofVertices_vertex (y : Fin 3 → ℚ) (i : Fin 3) : ofVertices y (vertex i) = y i := by
  have h (j : Fin 3) : vertex i = vertex j ↔ i = j := by
    rw [Subtype.ext_iff]; exact singleton_inj
  simp [ofVertices, h]

theorem ofVertices_mem (y : Fin 3 → ℚ) : ofVertices y ∈ cochains (diagram t) 0 := by
  refine mem_cochains_iff.2 fun J hJ => sum_eq_zero fun i _ => ite_eq_right ?_
  rintro rfl
  exact hJ (dim_vertex i)

private theorem ext_vertex {m m' : ∀ _ : boundary.faces, ℚ} (hm : m ∈ cochains (diagram t) 0)
    (hm' : m' ∈ cochains (diagram t) 0) (h : ∀ i, m (vertex i) = m' (vertex i)) : m = m' := by
  funext J
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_vertex_or_edge J
  · exact h i
  · have h1 : dim (edge i).1 ≠ 0 := by rw [dim_edge]; decide
    exact (mem_cochains_iff.1 hm _ h1).trans (mem_cochains_iff.1 hm' _ h1).symm

private theorem ext_edge {m m' : ∀ _ : boundary.faces, ℚ} (hm : m ∈ cochains (diagram t) 1)
    (hm' : m' ∈ cochains (diagram t) 1) (h : ∀ i, m (edge i) = m' (edge i)) : m = m' := by
  funext J
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_vertex_or_edge J
  · have h1 : dim (vertex i).1 ≠ 1 := by rw [dim_vertex]; decide
    exact (mem_cochains_iff.1 hm _ h1).trans (mem_cochains_iff.1 hm' _ h1).symm
  · exact h i

/-- For `t ≠ 1` the cohomology is zero in all degrees. In particular this is so for `t = -1`, where
the determinant of the coboundary is `-2`. -/
theorem acyclic_diagram (ht : t ≠ 1) : (cechFunctor.obj (diagram t)).Acyclic := by
  have ht' : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  intro p
  refine exactAt_cechFunctor_iff.2 fun (x : ∀ _ : boundary.faces, ℚ) hx h0 => ?_
  obtain ⟨h1, h2, h3⟩ := cobd_diagram (t := t) x
  replace h1 : (0 : ℚ) = x (vertex 1) - x (vertex 0) := (congrFun h0 (edge 2)).symm.trans h1
  replace h2 : (0 : ℚ) = x (vertex 2) - t * x (vertex 0) := (congrFun h0 (edge 1)).symm.trans h2
  replace h3 : (0 : ℚ) = x (vertex 2) - x (vertex 1) := (congrFun h0 (edge 0)).symm.trans h3
  by_cases hp : p = 0
  · subst hp
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    have h4 : x (vertex 0) = 0 := by
      have h5 : (1 - t) * x (vertex 0) = 0 := by linear_combination h1 + h3 - h2
      exact (mul_eq_zero.1 h5).resolve_left ht'
    refine ext_vertex (Submodule.zero_mem _) hx fun i => ?_
    fin_cases i
    · exact h4.symm
    · change (0 : ℚ) = x (vertex 1)
      linear_combination h1 - h4
    · change (0 : ℚ) = x (vertex 2)
      linear_combination h1 - h4 + h3
  by_cases hp' : p = 1
  · subst hp'
    let y₀ : ℚ := (x (edge 1) - x (edge 2) - x (edge 0)) / (1 - t)
    refine ⟨ofVertices ![y₀, y₀ + x (edge 2), y₀ + x (edge 2) + x (edge 0)], ofVertices_mem _,
      ext_edge (hasDegree_cobd 0 _ (ofVertices_mem _)) hx fun i => ?_⟩
    obtain ⟨h1, h2, h3⟩ := cobd_diagram (t := t)
      (ofVertices ![y₀, y₀ + x (edge 2), y₀ + x (edge 2) + x (edge 0)])
    simp only [ofVertices_vertex] at h1 h2 h3
    have h4 : (1 - t) * y₀ = x (edge 1) - x (edge 2) - x (edge 0) := mul_div_cancel₀ _ ht'
    fin_cases i
    · exact h3.trans (add_sub_cancel_left (y₀ + x (edge 2)) (x (edge 0)))
    · refine h2.trans ?_
      change y₀ + x (edge 2) + x (edge 0) - t * y₀ = x (edge 1)
      linear_combination h4
    · exact h1.trans (add_sub_cancel_left y₀ (x (edge 2)))
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    funext J
    refine (mem_cochains_iff.1 hx J fun h => ?_).symm
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_vertex_or_edge J
    · exact hp (h.symm.trans (dim_vertex i))
    · exact hp' (h.symm.trans (dim_edge i))

/-- For the constant diagram the cohomology in degree `0` is `ℚ`. -/
theorem homology_zero_diagram :
    Nonempty ((cechFunctor.obj (diagram 1)).homology 0 ≃ₗ[ℚ] ℚ) := by
  let f : ModuleCat.sectionsSubmodule (diagram 1) →ₗ[ℚ] ℚ :=
    { toFun s := s.1 (vertex 0), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have h1 (I J : boundary.faces) : weight 1 I J = 1 := by simp [weight]
  have hs (s : ∀ _ : boundary.faces, ℚ) (h0 : s ∈ ModuleCat.sectionsSubmodule (diagram 1))
      {I J : boundary.faces} (h : I ≤ J) : s I = s J := by
    have h2 : weight 1 I J * s I = s J := h0 (homOfLE h)
    rwa [h1, one_mul] at h2
  refine ⟨sectionsEquivHomology.symm ≪≫ₗ LinearEquiv.ofBijective f ⟨?_, fun a => ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨s, h⟩ (h0 : s (vertex 0) = 0)
    have h2 (i : Fin 3) : s (vertex i) = 0 := by
      fin_cases i
      · exact h0
      · exact (hs s h (J := edge 2) (by decide)).trans
          ((hs s h (I := vertex 0) (by decide)).symm.trans h0)
      · exact (hs s h (J := edge 1) (by decide)).trans
          ((hs s h (I := vertex 0) (by decide)).symm.trans h0)
    refine Subtype.ext (funext fun J => ?_)
    obtain ⟨i, hi⟩ := J.2.1
    exact (hs s h (I := vertex i) (singleton_subset_iff.2 hi)).symm.trans (h2 i)
  · refine ⟨⟨fun _ => a, fun {I J} f => ?_⟩, rfl⟩
    change weight 1 I J * a = a
    rw [h1, one_mul]

private theorem cobd_eq_zero {m : ∀ _ : boundary.faces, ℚ} (hm : m ∈ cochains (diagram t) 1) :
    cobd (diagram t) m = 0 := by
  funext J
  refine mem_cochains_iff.1 (hasDegree_cobd 1 _ hm) J fun h => ?_
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_vertex_or_edge J
  · exact absurd (h.symm.trans (dim_vertex i)) (by decide)
  · exact absurd (h.symm.trans (dim_edge i)) (by decide)

/-- For the constant diagram the cohomology in degree `1` is `ℚ`. The isomorphism maps the class of
a cochain to the alternating sum of its values at the edges. -/
theorem homology_one_diagram :
    Nonempty ((cechFunctor.obj (diagram 1)).homology 1 ≃ₗ[ℚ] ℚ) := by
  let e (i : Fin 3) : (∀ _ : boundary.faces, ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (edge i)
  let g : (∀ _ : boundary.faces, ℚ) →ₗ[ℚ] ℚ := e 2 - e 1 + e 0
  have hg (m : ∀ _ : boundary.faces, ℚ) : g m = m (edge 2) - m (edge 1) + m (edge 0) := rfl
  have h (x : ∀ _ : boundary.faces, ℚ) (hx : x ∈ cochains (diagram 1) 1) :
      g x = 0 ↔ ∃ y ∈ cochains (diagram 1) (1 - 1), cobd (diagram 1) y = x := by
    rw [hg]
    constructor
    · intro hgx
      refine ⟨ofVertices ![0, x (edge 2), x (edge 1)], ofVertices_mem _,
        ext_edge (hasDegree_cobd 0 _ (ofVertices_mem _)) hx fun i => ?_⟩
      obtain ⟨h1, h2, h3⟩ := cobd_diagram (t := 1) (ofVertices ![0, x (edge 2), x (edge 1)])
      simp only [ofVertices_vertex] at h1 h2 h3
      fin_cases i
      · refine h3.trans ?_
        change x (edge 1) - x (edge 2) = x (edge 0)
        linear_combination -hgx
      · refine h2.trans ?_
        change x (edge 1) - 1 * 0 = x (edge 1)
        ring
      · exact h1.trans (sub_zero _)
    · rintro ⟨(y : ∀ _ : boundary.faces, ℚ), -, hy⟩
      obtain ⟨h1, h2, h3⟩ := cobd_diagram (t := 1) y
      rw [hy] at h1 h2 h3
      replace h1 : x (edge 2) = y (vertex 1) - y (vertex 0) := h1
      replace h2 : x (edge 1) = y (vertex 2) - 1 * y (vertex 0) := h2
      replace h3 : x (edge 0) = y (vertex 2) - y (vertex 1) := h3
      linear_combination h1 - h2 + h3
  refine ⟨gradedComplexHomologyEquivOfSurjective (hDD := cobd_mul_self (diagram 1))
    (g ∘ₗ Submodule.subtype _) (fun a => ?_) fun x => h x.1 x.2.1⟩
  have h1 : (fun J : boundary.faces => if J = edge 2 then a else 0) ∈ cochains (diagram 1) 1 := by
    refine mem_cochains_iff.2 fun J hJ => ite_eq_right ?_
    rintro rfl
    exact hJ (dim_edge 2)
  refine ⟨⟨_, h1, cobd_eq_zero h1⟩, (hg _).trans ?_⟩
  change (if edge 2 = edge 2 then a else 0) - (if edge 1 = edge 2 then a else 0) +
    (if edge 0 = edge 2 then a else 0) = a
  simp [show edge 1 ≠ edge 2 by decide, show edge 0 ≠ edge 2 by decide]

end Triangle

end FaceDiagram
