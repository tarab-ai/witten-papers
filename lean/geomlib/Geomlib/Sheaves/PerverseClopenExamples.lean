/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConstantComplexes
import Geomlib.Sheaves.LefschetzExamples
import Geomlib.Sheaves.PerverseClopen

/-!
# Examples with one support for perverse sheaves and the decomposition theorem

Let `X` be a connected space to which we give the dimension `N`, with the family of closed subsets
that consists of `∅` and `X`. The perverse t-structure is the standard t-structure on the derived
category of sheaves, shifted by `N`. We show that the hypotheses of the theorems on perverse sheaves
have a common example that is not trivial: the constant complex on `X` whose stalks are the
cohomology `k`, `k ^ 2`, `k` of a complex torus of dimension `1`.

## Main definitions

* `PerverseClopenExamples.perverse`: the perverse t-structure.
* `PerverseClopenExamples.constTorus`, `PerverseClopenExamples.constTorusHom`: the constant complex
  and its operator of degree `2`.

## Main results

* `PerverseClopenExamples.isExactOn_pullback`, `PerverseClopenExamples.isExactOn_const`,
  `PerverseClopenExamples.isExactOn_closedPush`: functors that are exact up to a shift.
* `PerverseClopenExamples.decompositionTheorem_constTorus`: the decomposition theorem holds.
* `PerverseClopenExamples.hasSupportsIn_constTorus`: the only support is `X`.
* `PerverseClopenExamples.supportLE_constSheaf_shift_iff`: the condition on the supports for the
  shifted constant sheaf `k⟦m⟧` is `N ≤ m`.
* `PerverseClopenExamples.supportLE_constSheaf_algebraic_iff`,
  `PerverseClopenExamples.supportLE_skyscraperSheaf_algebraic`: the condition for the algebraic
  subsets of `ℂ^ι`, for the constant sheaf and for the skyscraper sheaf at a point.
* `PerverseClopenExamples.isLefschetz_of_isActionOf`: the action of the classes of degree `2` on the
  direct image under the inclusion of a contractible closed subset.
-/

open CategoryTheory Limits Pretriangulated Triangulated TopologicalSpace DerivedCategory

universe w w' u

namespace PerverseClopenExamples

open ModuleSheaf PerverseTStructure LefschetzExamples ClosedFamily

/-! ### The family with one support -/

section Family

variable (X : TopCat.{u}) [Nonempty X] (N : ℕ)

omit [Nonempty X] in
/-- **Example** for `ClosedFamily.IsFiniteClopen`: the family that consists of `∅` and `X`. -/
theorem isFiniteClopen_trivial : (trivial X N).IsFiniteClopen where
  finite := (Set.toFinite {⊥, ⊤}).to_subtype
  isOpen a := by
    obtain rfl | rfl := eq_bot_or_eq_trivialTop a
    exacts [isOpen_empty, isOpen_univ]
  top_mem := Or.inr rfl

omit [Nonempty X] in
theorem index_trivial (x : X) : (isFiniteClopen_trivial X N).index x = trivialTop N :=
  (eq_bot_or_eq_trivialTop _).resolve_left fun h => by
    have h1 := (isFiniteClopen_trivial X N).mem_index x
    rw [h] at h1
    exact h1

variable (k : Type u) [Field k] [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]

/-- The perverse t-structure on `X` for the family that consists of `∅` and `X`, where `X` has the
dimension `N`. -/
noncomputable abbrev perverse : PerverseTStructure (trivial X N)
    (𝟭 (DerivedCategory (ModuleSheaf k X))) := ofIsFiniteClopen (isFiniteClopen_trivial X N)

variable {X N k}

theorem perverse_isLE_iff {K : DerivedCategory (ModuleSheaf k X)} {n : ℤ} :
    (perverse X N k).t.IsLE K n ↔ ∀ x j, n - N < j → IsZero ((stalkHomology k x j).obj K) := by
  refine ofIsFiniteClopen_isLE_iff.trans (forall_congr' fun x => ?_)
  rw [index_trivial, dim_trivialTop]

theorem perverse_isGE_iff {K : DerivedCategory (ModuleSheaf k X)} {n : ℤ} :
    (perverse X N k).t.IsGE K n ↔ ∀ x j, j < n - N → IsZero ((stalkHomology k x j).obj K) := by
  refine ofIsFiniteClopen_isGE_iff.trans (forall_congr' fun x => ?_)
  rw [index_trivial, dim_trivialTop]

/-- **Example** for `CategoryTheory.Triangulated.TStructure.IsExactOn` with a functor that is not a
shift: the inverse image under a continuous map `f : Y ⟶ X`, where `X` has the dimension `N` and `Y`
has the dimension `N'`. -/
theorem isExactOn_pullback {Y : TopCat.{u}} [Nonempty Y] {N' : ℕ} (f : Y ⟶ X)
    (F : DerivedCategory (ModuleSheaf k X)) : (perverse X N k).t.IsExactOn (perverse Y N' k).t
      (pullback k f).mapDerivedCategory (N' - N) F :=
  .of_forall
    (fun K n h => perverse_isLE_iff.2 fun y j hj => (perverse_isLE_iff.1 h (f y) j
      (by lia)).of_iso ((pullbackStalkHomologyIso f y j).app K))
    (fun K n h => perverse_isGE_iff.2 fun y j hj => (perverse_isGE_iff.1 h (f y) j
      (by lia)).of_iso ((pullbackStalkHomologyIso f y j).app K)) F

/-! ### The direct image from a closed subset -/

variable {Z : Closeds X}

variable (k Z) in
/-- The functor `i_*` for the inclusion `i` of the closed subset `Z`. -/
noncomputable abbrev closedPush :
    DerivedCategory (ModuleSheaf k (TopCat.of Z)) ⥤ DerivedCategory (ModuleSheaf k X) :=
  (pushforward k (closedIncl Z)).mapDerivedCategory

/-- The direct image under the inclusion of a closed subset is exact. -/
theorem isExactOn_closedPush [Nonempty Z] (G : DerivedCategory (ModuleSheaf k (TopCat.of Z))) :
    (perverse (TopCat.of Z) N k).t.IsExactOn (perverse X N k).t (closedPush k Z) 0 G := by
  have key (K : DerivedCategory (ModuleSheaf k (TopCat.of Z))) (j : ℤ)
      (h : ∀ z : TopCat.of Z, IsZero ((stalkHomology k z j).obj K)) (x : X) :
      IsZero ((stalkHomology k x j).obj ((closedPush k Z).obj K)) := by
    by_cases hx : x ∈ Z
    · let z : TopCat.of Z := ⟨x, hx⟩
      have : IsIso ((closedAdj k Z).counit.app K) := inferInstance
      exact (h z).of_iso (((pullbackStalkHomologyIso (closedIncl Z) z j).app _).symm ≪≫
        (stalkHomology k z j).mapIso (asIso ((closedAdj k Z).counit.app K)))
    · exact (supportedOn_pushforward (isClosedEmbedding_closedIncl Z) _ x
        (by rwa [range_closedIncl])).of_iso ((stalk k x).mapIso
          (((pushforward k (closedIncl Z)).mapDerivedCategoryHomologyIso j).app K))
  exact .of_forall
    (fun K n h => perverse_isLE_iff.2 fun x j hj =>
      key K j (fun z => perverse_isLE_iff.1 h z j (by lia)) x)
    (fun K n h => perverse_isGE_iff.2 fun x j hj =>
      key K j (fun z => perverse_isGE_iff.1 h z j (by lia)) x) G

end Family

/-! ### The condition on the supports -/

section SupportLE

variable (k : Type u) [Field k]

/-- The constant sheaf `k` on `X`, in degree `0`. -/
noncomputable abbrev constSheaf (X : TopCat.{u}) [HasDerivedCategory.{w} (ModuleSheaf k X)] :
    DerivedCategory (ModuleSheaf k X) :=
  (singleFunctor (ModuleSheaf k X) 0).obj ((const k X).obj (.of k k))

variable {k} {X : TopCat.{u}} [HasDerivedCategory.{w} (ModuleSheaf k X)]

theorem not_isZero_stalk_homology_constSheaf (x : X) :
    ¬ IsZero ((stalk k x).obj ((homologyFunctor (ModuleSheaf k X) 0).obj (constSheaf k X))) :=
  fun h => not_subsingleton k (ModuleCat.isZero_iff_subsingleton.1
    (h.of_iso (((constStalkIso k x).app (.of k k)).symm ≪≫ (stalk k x).mapIso
      ((singleFunctorCompHomologyFunctorIso (ModuleSheaf k X) 0).app _).symm)))

/-- **Example** for `ClosedFamily.supportLE_shift_iff` and `ClosedFamily.supportLE_trivial_iff`: on
a space of dimension `N` the complex `k⟦m⟧` satisfies the condition on the supports of perverse
sheaves if and only if `N ≤ m`. -/
theorem supportLE_constSheaf_shift_iff [Nonempty X] {N : ℕ} {m : ℤ} :
    (trivial X N).supportLE 0 ((constSheaf k X)⟦m⟧) ↔ N ≤ m := by
  rw [supportLE_shift_iff, supportLE_trivial_iff]
  refine ⟨fun h => ?_, fun h i hi => isZero_homologyFunctor_singleFunctor_obj (by lia) _⟩
  by_contra hm
  obtain ⟨x⟩ := ‹Nonempty X›
  exact not_isZero_stalk_homology_constSheaf x ((stalk k x).map_isZero (h 0 (by lia)))

section Algebraic

variable {ι : Type} [Finite ι] {k : Type} [Field k]
  [HasDerivedCategory.{w} (ModuleSheaf k (TopCat.of (ι → ℂ)))]

/-- **Example** for `ClosedFamily.dim_algebraicSet_bot`: the constant sheaf on `ℂ^ι` in degree `0`
satisfies the condition on the supports in degree `n` if and only if `n` is at least the number of
the coordinates. For `ℂ²` this number is `2`. -/
theorem supportLE_constSheaf_algebraic_iff {n : ℤ} :
    (algebraic ι).supportLE n (constSheaf k (TopCat.of (ι → ℂ))) ↔ (Nat.card ι : ℤ) ≤ n := by
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := h 0
    have h1 (x : ι → ℂ) : x ∈ (a : Closeds (ι → ℂ)) :=
      by_contra fun hx => not_isZero_stalk_homology_constSheaf (k := k) (X := TopCat.of (ι → ℂ)) x
        (ha' x hx)
    have h2 : a = algebraicSet ⊥ := Subtype.ext (Closeds.ext (Set.ext fun x =>
      iff_of_true (h1 x) (by simp)))
    subst h2
    rw [← dim_algebraicSet_bot]
    simpa using ha fun h0 => by
      have h3 := h1 0
      rw [h0] at h3
      exact h3
  · obtain rfl | hi := eq_or_ne i 0
    · refine ⟨algebraicSet ⊥, fun _ => by rwa [dim_algebraicSet_bot, add_zero], fun x hx => ?_⟩
      exact absurd (by simp) hx
    · exact ⟨⊥, fun h0 => absurd rfl h0, sheafSupport_bot_iff.2
        (isZero_homologyFunctor_singleFunctor_obj hi _)⟩

/-- **Example** for `ClosedFamily.dim_algebraicSet_singleton`: the skyscraper sheaf at a point of
`ℂ^ι`, in degree `0`, satisfies the condition on the supports in degree `0`. -/
theorem supportLE_skyscraperSheaf_algebraic (x : ι → ℂ)
    [∀ U : Opens (TopCat.of (ι → ℂ)), Decidable (x ∈ U)] :
    (algebraic ι).supportLE 0 ((singleFunctor (ModuleSheaf k (TopCat.of (ι → ℂ))) 0).obj
      (skyscraperSheaf (X := TopCat.of (ι → ℂ)) x (.of k k))) := fun i => by
  obtain rfl | hi := eq_or_ne i 0
  · obtain ⟨h1, h2⟩ := dim_algebraicSet_singleton x
    refine ⟨_, fun _ => by rw [h2]; rfl, fun y hy => ?_⟩
    have hyx : y ≠ x := fun h => hy (h1.ge h)
    refine IsZero.of_iso ?_ ((stalk k (X := TopCat.of (ι → ℂ)) y).mapIso
      ((singleFunctorCompHomologyFunctorIso (ModuleSheaf k (TopCat.of (ι → ℂ))) 0).app _))
    exact (skyscraperPresheafStalkOfNotSpecializesIsTerminal (X := TopCat.of (ι → ℂ)) x _
      fun h => hyx (h.mem_closed isClosed_singleton rfl)).isZero
  · exact ⟨⊥, fun h0 => absurd rfl h0, sheafSupport_bot_iff.2
      (isZero_homologyFunctor_singleFunctor_obj hi _)⟩

end Algebraic

end SupportLE

/-! ### Constant complexes -/

section Const

variable {k : Type u} [Field k] [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)] {X : TopCat.{u}}

/-- The stalks of the homology sheaves of a constant complex. -/
noncomputable def constStalkHomologyIso (x : X) (n : ℤ) :
    (const k X).mapDerivedCategory ⋙ stalkHomology k x n ≅ homologyFunctor (ModuleCat.{u} k) n :=
  Functor.isoWhiskerRight ((const k X).mapDerivedCategoryHomologyIso n) (stalk k x) ≪≫
    Functor.isoWhiskerLeft (homologyFunctor (ModuleCat.{u} k) n) (constStalkIso k x) ≪≫
      Functor.rightUnitor _

/-- The functor that maps a complex of vector spaces to the constant complex on `X` is exact, up to
a shift by the dimension `N` of `X`. -/
theorem isExactOn_const [Nonempty X] {N : ℕ} (K : DerivedCategory (ModuleCat.{u} k)) :
    TStructure.t.IsExactOn (perverse X N k).t (const k X).mapDerivedCategory N K :=
  .of_forall
    (fun K n h => perverse_isLE_iff.2 fun x j hj => ((DerivedCategory.isLE_iff _ _).1 h j
      (by lia)).of_iso ((constStalkHomologyIso x j).app K))
    (fun K n h => perverse_isGE_iff.2 fun x j hj => ((DerivedCategory.isGE_iff _ _).1 h j
      (by lia)).of_iso ((constStalkHomologyIso x j).app K)) K

/-- The homology sheaves of a constant complex are local systems, if the homology is finite. -/
theorem isLocalSystem_homology_const {K : DerivedCategory (ModuleCat.{u} k)}
    (hK : ∀ n, Module.Finite k ((homologyFunctor (ModuleCat.{u} k) n).obj K)) (n : ℤ) :
    IsLocalSystem ((homologyFunctor (ModuleSheaf k X) n).obj
      ((const k X).mapDerivedCategory.obj K)) :=
  have := hK n
  (isLocalSystem_const _).of_iso (((const k X).mapDerivedCategoryHomologyIso n).app K).symm

variable (k X)

/-- The constant complex on `X` with the stalks `k`, `k ^ 2`, `k` in the degrees `0`, `1`, `2`, the
cohomology of a complex torus of dimension `1`. -/
noncomputable abbrev constTorus : DerivedCategory (ModuleSheaf k X) :=
  (const k X).mapDerivedCategory.obj (torusComplex k)

/-- The operator of degree `2` on `constTorus k X`. -/
noncomputable abbrev constTorusHom : ShiftedHom (constTorus k X) (constTorus k X) (2 : ℤ) :=
  (torusHom k).map (const k X).mapDerivedCategory

variable {k X}

variable [Nonempty X] {N : ℕ}

/-- **Example** for `PerverseTStructure.DecompositionTheorem`. For `N = 1` the centre is `2`. -/
theorem decompositionTheorem_constTorus [PreconnectedSpace X] :
    (perverse X N k).DecompositionTheorem (constTorusHom k X) (1 + N) where
  bounded := (isExactOn_const (X := X) (N := N) (torusComplex k)).bounded bounded_torusComplex
    (isLefschetz_torusHom.nonempty_splitting bounded_torusComplex).some
  isLefschetz := isLefschetz_torusHom.map_of_isExactOn bounded_torusComplex (isExactOn_const _)
  isStrictlyDecomposable := isStrictlyDecomposable_ofIsFiniteClopen
    (fun a => by
      obtain rfl | rfl := eq_bot_or_eq_trivialTop a
      · refine Set.Subsingleton.isPreconnected fun x hx => ?_
        exact absurd ((isFiniteClopen_trivial X N).index_le_iff.1 (mem_part.1 hx).le) id
      · convert isPreconnected_univ (α := X)
        exact Set.eq_univ_of_forall fun x => mem_part.2 (index_trivial X N x))
    fun a n => (isLocalSystem_homology_const
      (fun n => (finrank_homology_torusComplex n).1) n).isLocalSystemOn _

omit [Nonempty X] in
/-- All perverse cohomology objects of `constTorus k X` have the support `X`. -/
theorem hasSupportsIn_constTorus :
    (perverse X N k).HasSupportsIn (constTorus k X) {trivialTop N} :=
  hasSupportsIn_ofIsFiniteClopen fun _ ha x hx =>
    absurd ((mem_part.1 hx).symm.trans (index_trivial X N x)) ha

/-- **Example** for `CategoryTheory.Triangulated.TStructure.IsLefschetz.map_of_isExactOn`: the
inverse image under a map `f` from a space of dimension `N'`. The functor is exact on
`constTorus k X` up to a shift by `N' - N`. -/
example {Y : TopCat.{u}} [Nonempty Y] {N' : ℕ} (f : Y ⟶ X) [PreconnectedSpace X] :
    (perverse Y N' k).t.IsLefschetz ((constTorusHom k X).map (pullback k f).mapDerivedCategory)
      (1 + N + (N' - N)) :=
  have h := decompositionTheorem_constTorus (k := k) (X := X) (N := N)
  h.isLefschetz.map_of_isExactOn h.bounded (isExactOn_pullback f _)

/-- **Example** for `CategoryTheory.Triangulated.TStructure.Splitting.IsNormalized.map_proj_comp_ι`:
the inverse image under `f` maps the normalized splitting of `constTorus ℚ X` to the normalized
splitting of its inverse image. -/
example [∀ Y : TopCat.{0}, HasDerivedCategory.{w} (ModuleSheaf ℚ Y)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} ℚ)] {X Y : TopCat.{0}} [ConnectedSpace X] [Nonempty Y]
    {N N' : ℕ} (f : Y ⟶ X) :
    ∃ (hF : (perverse X N ℚ).t.bounded (constTorus ℚ X))
      (hF' : (perverse Y N' ℚ).t.bounded ((pullback ℚ f).mapDerivedCategory.obj (constTorus ℚ X)))
      (s : (perverse X N ℚ).t.Splitting (constTorus ℚ X)) (s' : (perverse Y N' ℚ).t.Splitting _),
      s.IsNormalized hF (constTorusHom ℚ X) ∧
      s'.IsNormalized hF' ((constTorusHom ℚ X).map (pullback ℚ f).mapDerivedCategory) ∧
      ∀ n : ℤ, (pullback ℚ f).mapDerivedCategory.map (s.proj hF n ≫ s.ι n) =
        s'.proj hF' (n + (N' - N)) ≫ s'.ι (n + (N' - N)) := by
  have h := decompositionTheorem_constTorus (k := ℚ) (X := X) (N := N)
  have hG := isExactOn_pullback (N := N) (N' := N') f (constTorus ℚ X)
  obtain ⟨s, hs, -⟩ := h.isLefschetz.existsUnique_isNormalized h.bounded
  have hF' := hG.bounded h.bounded s
  obtain ⟨s', hs', -⟩ :=
    (h.isLefschetz.map_of_isExactOn h.bounded hG).existsUnique_isNormalized hF'
  exact ⟨h.bounded, hF', s, s', hs, hs', hs.map_proj_comp_ι h.isLefschetz hG hs'⟩

/-- **Example** for `CategoryTheory.Triangulated.TStructure.IsExactOn.comp` and
`CategoryTheory.Triangulated.TStructure.IsExactOn.of_natIso`: the functor of the constant complexes
on `Y` is isomorphic to the functor of the constant complexes on `X`, followed by the inverse image
under `f : Y ⟶ X`. So it is exact on `torusComplex k`. -/
example {Y : TopCat.{u}} [Nonempty Y] {N' : ℕ} (f : Y ⟶ X) : TStructure.t.IsExactOn
    (perverse Y N' k).t (const k Y).mapDerivedCategory (N + (N' - N)) (torusComplex k) :=
  ((isExactOn_const (X := X) (N := N) _).comp bounded_torusComplex
    (isLefschetz_torusHom.nonempty_splitting bounded_torusComplex).some
      (isExactOn_pullback f _)).of_natIso (constComplexPullbackIso f)

/-! ### Classes on the source of a direct image -/

section DirectImage

variable {Z : Closeds X}

theorem constTorusHom_ne_zero {X : TopCat.{u}} [ContractibleSpace X] : constTorusHom k X ≠ 0 :=
  fun h => torusHom_ne_zero (k := k) ((bijective_const_map X bounded_torusComplex
    bounded_torusComplex 2).injective (h.trans (ShiftedHom.map_zero _).symm))

/-- On a contractible space the space of the operators of degree `2` has dimension `1`. -/
theorem finrank_shiftedHom_constTorus {X : TopCat.{u}} [ContractibleSpace X] :
    Module.finrank k (ShiftedHom (constTorus k X) (constTorus k X) (2 : ℤ)) = 1 :=
  finrank_eq_one (constTorusHom k X) constTorusHom_ne_zero fun θ => by
    obtain ⟨α, rfl⟩ := (bijective_const_map X (k := k) bounded_torusComplex
      bounded_torusComplex 2).surjective θ
    obtain ⟨c, rfl⟩ := exists_smul_torusHom_eq α
    exact ⟨c, (ShiftedHom.map_smul ..).symm⟩

/-- **Example** for `CategoryTheory.Triangulated.TStructure.isLefschetz_units_smul_iff`: on a
contractible space every operator of degree `2` that is not zero is a multiple of `constTorusHom` by
a unit of `k`, and so it satisfies the hypothesis of Deligne's theorem. -/
example {X : TopCat.{u}} [ContractibleSpace X]
    {θ : ShiftedHom (constTorus k X) (constTorus k X) (2 : ℤ)} (hθ : θ ≠ 0) :
    (perverse X N k).t.IsLefschetz θ (1 + N) := by
  have h := decompositionTheorem_constTorus (k := k) (X := X) (N := N)
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one
    (finrank_shiftedHom_constTorus (k := k) (X := X)) constTorusHom_ne_zero θ
  have ha : a ≠ 0 := fun h => hθ (by rw [h, zero_smul])
  exact (TStructure.isLefschetz_units_smul_iff (Units.mk0 a ha)).2 h.isLefschetz

omit [Nonempty X] [HasDerivedCategory.{w'} (ModuleCat.{u} k)] in
/-- **Example** for `ModuleSheaf.IsDirectImage.existsUnique_iso`: the homology sheaves of every
direct image under the inclusion of a closed subset `Z` are zero outside `Z`. By the theorem it is
enough to know this for one direct image. -/
example {G : DerivedCategory (ModuleSheaf k (TopCat.of Z))} {F : DerivedCategory (ModuleSheaf k X)}
    {ε : (pullback k (closedIncl Z)).mapDerivedCategory.obj F ⟶ G}
    (h : IsDirectImage (closedIncl Z) ε) (n : ℤ) :
    supportedOn k (Z : Set X) ((homologyFunctor (ModuleSheaf k X) n).obj F) := by
  obtain ⟨e, -, -⟩ := (isDirectImage_counit (closedAdj k Z) G).existsUnique_iso h
  refine ObjectProperty.prop_of_iso (supportedOn k (X := X) (Z : Set X))
    ((((pushforward k (closedIncl Z)).mapDerivedCategoryHomologyIso n).app G).symm ≪≫
      (homologyFunctor (ModuleSheaf k X) n).mapIso e) ?_
  have h1 := supportedOn_pushforward (isClosedEmbedding_closedIncl Z)
    ((homologyFunctor (ModuleSheaf k (TopCat.of Z)) n).obj G)
  rwa [range_closedIncl] at h1

omit [Nonempty X] [HasDerivedCategory.{w'} (ModuleCat.{u} k)] in
/-- **Example** for `ModuleSheaf.BijectiveOnPullback.of_isDirectImage`: for the inclusion `i` of a
closed subset, `i_* G` is the direct image of its inverse image. -/
example (K : DerivedCategory (ModuleSheaf k X))
    (G : DerivedCategory (ModuleSheaf k (TopCat.of Z))) :
    BijectiveOnPullback (closedIncl Z) K ((closedPush k Z).obj G) :=
  .of_isDirectImage (fun K' => by
    let ε := (closedAdj k Z).counit.app G
    have h1 := isDirectImage_counit (closedAdj k Z) G K'
    have h2 : Function.Bijective fun β : (toClosed k Z).obj K' ⟶ (toClosed k Z).obj
        ((closedPush k Z).obj G) => β ≫ ε := (asIso ε).homToEquiv.bijective
    refine (Function.Bijective.of_comp_iff' h2 _).1 ?_
    simpa only [Function.comp_def, Category.comp_id] using h1) K

/-- **Example** for `ModuleSheaf.IsDirectImage`, `ModuleSheaf.IsActionOf` and
`ModuleSheaf.isLefschetz_of_finrank_eq_one`: let `i` be the inclusion of a contractible closed
subset `Z`, and let `G = constTorus k Z`. There is a class `θ : G ⟶ G⟦2⟧` that is not zero, and the
action on `i_* G` of every such class satisfies the hypothesis of the relative hard Lefschetz
theorem. -/
theorem isLefschetz_of_isActionOf [ContractibleSpace Z]
    {θ : ShiftedHom (constTorus k (TopCat.of Z)) (constTorus k (TopCat.of Z)) (2 : ℤ)} (hθ : θ ≠ 0)
    {β : ShiftedHom ((closedPush k Z).obj (constTorus k (TopCat.of Z)))
      ((closedPush k Z).obj (constTorus k (TopCat.of Z))) (2 : ℤ)}
    (hβ : IsActionOf (R := 𝟭 _) ((closedAdj k Z).counit.app (constTorus k (TopCat.of Z))) β θ) :
    (perverse X N k).t.IsLefschetz β (1 + N) := by
  let G := constTorus k (TopCat.of Z)
  let ε := (closedAdj k Z).counit.app G
  have hε : IsDirectImage (closedIncl Z) ε := isDirectImage_counit (closedAdj k Z) G
  have : IsIso ε := inferInstanceAs (IsIso ((closedAdj k Z).counit.app G))
  let P := (pullback k (closedIncl Z)).mapDerivedCategory
  -- the action of `constTorusHom` is its image under `i_*`
  let α := (constTorusHom k (TopCat.of Z)).map (closedPush k Z)
  have h1 : (perverse X N k).t.IsLefschetz α (1 + N) := by
    have h := decompositionTheorem_constTorus (k := k) (X := TopCat.of Z) (N := N)
    simpa using h.isLefschetz.map_of_isExactOn h.bounded (isExactOn_closedPush _)
  let η : ShiftedHom G G (2 : ℤ) := inv ε ≫ (α.map (𝟭 _)).map P ≫ (shiftFunctor _ (2 : ℤ)).map ε
  have h2 : IsActionOf (R := 𝟭 _) (F := (closedPush k Z).obj G) ε α η :=
    (IsIso.hom_inv_id_assoc ε _).symm
  exact isLefschetz_of_finrank_eq_one (R := 𝟭 _) (F := (closedPush k Z).obj G) hε
    finrank_shiftedHom_constTorus h2 hβ hθ h1

/-- The class `constTorusHom` is not zero and acts on the direct image, so it satisfies the
hypotheses of `PerverseClopenExamples.isLefschetz_of_isActionOf`. -/
example [ContractibleSpace Z] : ∃ β, IsActionOf (R := 𝟭 _) (F := (closedPush k Z).obj
    (constTorus k (TopCat.of Z))) ((closedAdj k Z).counit.app (constTorus k (TopCat.of Z))) β
      (constTorusHom k (TopCat.of Z)) ∧ (perverse X N k).t.IsLefschetz β (1 + N) := by
  obtain ⟨β, hβ, -⟩ := existsUnique_isActionOf (R := 𝟭 _)
    (F := (closedPush k Z).obj (constTorus k (TopCat.of Z)))
    (isDirectImage_counit (closedAdj k Z) (constTorus k (TopCat.of Z)))
    (constTorusHom k (TopCat.of Z))
  exact ⟨β, hβ, isLefschetz_of_isActionOf constTorusHom_ne_zero hβ⟩

end DirectImage

end Const

end PerverseClopenExamples
