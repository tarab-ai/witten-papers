/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ClopenParts
import Geomlib.Sheaves.ExactOn

/-!
# The perverse t-structure for a finite family of open and closed sets

Let `𝒞` be a finite family of closed subsets of `X` with dimensions such that all sets of the family
are open and `X` belongs to the family. Then `X` is a finite disjoint union of strata: the stratum
of `a` consists of the points for which `a` is the smallest set of the family. We construct the
perverse t-structure on the derived category of all sheaves. On the stratum of `a` it is the
standard t-structure, shifted by the dimension of `a`. We show that morphisms extend, and that every
perverse sheaf has a decomposition by strict support. If the strata are connected and the homology
sheaves of `F` are local systems on the strata, then `F` is strictly decomposable.

For a connected space `X` and the family that consists of `∅` and `X` this is the case of one
support.

## Main definitions

* `ClosedFamily.IsFiniteClopen`: the condition on the family.
* `ClosedFamily.IsFiniteClopen.stratum`: the strata.
* `PerverseTStructure.ofIsFiniteClopen`: the perverse t-structure.
* `PerverseTStructure.decomposition`: the decomposition of a perverse sheaf by strict support.

## Main results

* `PerverseTStructure.hasExtensions_ofIsFiniteClopen`: morphisms extend.
* `PerverseTStructure.hasSupportsIn_ofIsFiniteClopen`: the supports of a complex are given by its
  homology sheaves.
* `PerverseTStructure.isStrictlyDecomposable_ofIsFiniteClopen`: the decomposition by strict support.
-/

open CategoryTheory Limits Pretriangulated Triangulated TopologicalSpace DerivedCategory

universe w v u

/-! ### Families of open and closed sets -/

namespace ClosedFamily

/-- **A finite family of open and closed sets** that contains the whole space. -/
structure IsFiniteClopen {X : Type*} [TopologicalSpace X] (𝒞 : ClosedFamily X) : Prop where
  finite : Finite 𝒞.sets
  isOpen (a : 𝒞.sets) : IsOpen ((a : Closeds X) : Set X)
  top_mem : ⊤ ∈ 𝒞.sets

namespace IsFiniteClopen

variable {X : Type*} [TopologicalSpace X] {𝒞 : ClosedFamily X} (h : 𝒞.IsFiniteClopen)

include h in
/-- Every point lies in a smallest set of the family. -/
private theorem exists_least (x : X) :
    ∃ a : 𝒞.sets, x ∈ (a : Closeds X) ∧ ∀ b : 𝒞.sets, x ∈ (b : Closeds X) → a ≤ b := by
  have := h.finite
  obtain ⟨a, ha, ha'⟩ := (Set.toFinite {a : 𝒞.sets | x ∈ (a : Closeds X)}).exists_minimal
    ⟨⟨⊤, h.top_mem⟩, Set.mem_univ x⟩
  exact ⟨a, ha, fun b hb => (ha' (show x ∈ ((a ⊓ b : 𝒞.sets) : Closeds X) from ⟨ha, hb⟩)
    inf_le_left).trans inf_le_right⟩

/-- The smallest set of the family that contains `x`, as a function of `x`. -/
noncomputable def index : LocallyConstant X 𝒞.sets where
  toFun x := (h.exists_least x).choose
  isLocallyConstant := (IsLocallyConstant.iff_exists_open _).2 fun x => by
    have := h.finite
    have h1 := (h.exists_least x).choose_spec
    refine ⟨((h.exists_least x).choose : Closeds X) ∩
      ⋂ b : {b : 𝒞.sets // x ∉ (b : Closeds X)}, ((b : 𝒞.sets) : Set X)ᶜ,
      (h.isOpen _).inter (isOpen_iInter_of_finite fun b => (b : 𝒞.sets).1.isClosed.isOpen_compl),
      ⟨h1.1, Set.mem_iInter.2 fun b => b.2⟩, fun y hy => ?_⟩
    have h2 := (h.exists_least y).choose_spec
    refine le_antisymm (h2.2 _ hy.1) (h1.2 _ (not_not.1 fun hx => ?_))
    exact Set.mem_iInter.1 hy.2 ⟨_, hx⟩ h2.1

theorem mem_index (x : X) : x ∈ (h.index x : Closeds X) := (h.exists_least x).choose_spec.1

theorem index_le_iff {x : X} {a : 𝒞.sets} : h.index x ≤ a ↔ x ∈ (a : Closeds X) :=
  ⟨fun h1 => h1 (h.mem_index x), (h.exists_least x).choose_spec.2 a⟩

end IsFiniteClopen

end ClosedFamily

/-! ### The perverse t-structure -/

namespace PerverseTStructure

variable {k : Type u} [Field k] {X : TopCat.{u}}
  [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)] {𝒞 : ClosedFamily X}
  (h𝒞 : 𝒞.IsFiniteClopen)

open ModuleSheaf

include h𝒞 in
/-- The condition on the supports, in terms of stalks. -/
theorem supportLE_iff_of_isFiniteClopen {K : DerivedCategory (ModuleSheaf k X)} {n : ℤ} :
    𝒞.supportLE n K ↔
      ∀ x j, n - 𝒞.dim (h𝒞.index x) < j → IsZero ((stalkHomology k x j).obj K) := by
  classical
  have := h𝒞.finite
  have := Fintype.ofFinite 𝒞.sets
  refine ⟨fun h x j hj => ?_, fun h j => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := h j
    refine ha' x fun hx => ?_
    have h1 := ha (fun h0 => by
      have h2 : x ∈ (a : Closeds X) := hx
      rw [h0] at h2
      exact h2)
    have h2 := 𝒞.dim_mono (h𝒞.index_le_iff.2 hx)
    lia
  · let S : Finset 𝒞.sets := Finset.univ.filter fun a =>
      ∃ x, h𝒞.index x = a ∧ ¬ IsZero ((stalkHomology k x j).obj K)
    refine ⟨S.sup id, ?_, fun x hx => ?_⟩
    · refine Finset.sup_induction (p := fun a : 𝒞.sets =>
        (a : Closeds X) ≠ ⊥ → (𝒞.dim a : ℤ) + j ≤ n) (fun h0 => absurd rfl h0) ?_ ?_
      · intro a ha b hb hab
        by_cases ha0 : a = ⊥
        · subst ha0
          rw [bot_sup_eq] at hab ⊢
          exact hb hab
        by_cases hb0 : b = ⊥
        · subst hb0
          rw [sup_bot_eq] at hab ⊢
          exact ha hab
        have h1 := ha fun h0 => ha0 (𝒞.coe_eq_bot_iff.1 h0)
        have h2 := hb fun h0 => hb0 (𝒞.coe_eq_bot_iff.1 h0)
        rw [𝒞.dim_sup]
        rcases max_cases (𝒞.dim a) (𝒞.dim b) with h3 | h3 <;> rw [h3.1] <;> assumption
      · rintro a ha -
        obtain ⟨-, x, rfl, hx⟩ := Finset.mem_filter.1 ha
        exact not_lt.1 fun h1 => hx (h x j (by change _ < _ at h1; dsimp only [id] at h1; lia))
    · by_contra h0
      refine hx (h𝒞.index_le_iff.1 (Finset.le_sup (f := id) (Finset.mem_filter.2
        ⟨Finset.mem_univ _, x, rfl, h0⟩)))

/-- A morphism that is zero outside `b` is zero on the parts of `X` outside `b`. -/
theorem restrictClosed_map_eq_zero {b Z : Closeds X} (hZ : ∀ x ∈ Z, x ∉ b)
    {K L : DerivedCategory (ModuleSheaf k X)} {f : K ⟶ L} (hf : (restrictCompl k b).map f = 0) :
    (derivedRestrictClosed k Z).map f = 0 := by
  let g : TopCat.of Z ⟶ TopCat.of b.compl :=
    TopCat.ofHom ⟨fun z => ⟨z, hZ z z.2⟩, by fun_prop⟩
  have e : restrictCompl k b ⋙ (pullback k g).mapDerivedCategory ≅ toClosed k Z :=
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategory (pullbackComp k g (openIncl b.compl)).symm
  have h1 : (toClosed k Z).map f = 0 := by
    have h2 := e.hom.naturality f
    rw [← cancel_epi (e.hom.app K), ← h2, Functor.comp_map, hf, Functor.map_zero, zero_comp,
      comp_zero]
  rw [Functor.comp_map, h1, Functor.map_zero]

/-- A natural endomorphism of the identity that is zero after composition with a morphism `f` of the
heart is zero on the image of `f`. -/
private theorem app_image_eq_zero {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {t : TStructure C} (ε : 𝟭 C ⟶ 𝟭 C) {P Q : t.heart.FullSubcategory} (f : P ⟶ Q)
    (h : ε.app P.obj ≫ f.hom = 0) : ε.app (Abelian.image f).obj = 0 := by
  let e (K : t.heart.FullSubcategory) : K ⟶ K := ObjectProperty.homMk (ε.app K.obj)
  have he {K L : t.heart.FullSubcategory} (g : K ⟶ L) : e K ≫ g = g ≫ e L :=
    ObjectProperty.hom_ext _ (ε.naturality g.hom).symm
  have h1 : e P ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f), zero_comp, Category.assoc, Abelian.image.fac]
    exact ObjectProperty.hom_ext _ h
  have h2 : e (Abelian.image f) = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage f), comp_zero, ← he, h1]
  exact congrArg (fun g => g.hom) h2

/-- If a morphism `f` of the heart of a t-structure is zero on the part `i` of `X`, then its image
is zero on this part. -/
private theorem isZero_partComplex_image {ι : Type v} [Finite ι] (σ : LocallyConstant X ι) (i : ι)
    {t : TStructure (DerivedCategory (ModuleSheaf k X))} {P Q : t.heart.FullSubcategory}
    (f : P ⟶ Q) (hf : (derivedRestrictClosed k (part σ i)).map f.hom = 0) :
    IsZero (partComplex σ (Abelian.image f).obj i) := by
  let ε : 𝟭 (DerivedCategory (ModuleSheaf k X)) ⟶ 𝟭 _ :=
    { app K := toPart σ K i ≫ ofPart σ K i
      naturality K L g := by
        refine (toDerivedRestrictClosed_naturality_assoc (part σ i) g _).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        exact congrArg (_ ≫ ·) (ofPart_naturality σ g i) }
  have h1 : ε.app (Abelian.image f).obj = 0 := app_image_eq_zero ε f (by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (ofPart_naturality σ (K := P.obj) (L := Q.obj) f.hom i).symm).trans ?_)
    rw [hf, zero_comp, comp_zero])
  have h2 : toPart σ (Abelian.image f).obj i ≫ ofPart σ (Abelian.image f).obj i = 0 := h1
  have h3 : ofPart σ (Abelian.image f).obj i ≫ (toPart σ (Abelian.image f).obj i ≫
      ofPart σ (Abelian.image f).obj i) ≫ toPart σ (Abelian.image f).obj i = 𝟙 _ := by
    rw [Category.assoc, ofPart_toPart, Category.comp_id, ofPart_toPart]
  rw [IsZero.iff_id_eq_zero, ← h3, h2, zero_comp, comp_zero]

include h𝒞 in
private theorem isZero_stalk_image {b : 𝒞.sets} {t : TStructure (DerivedCategory (ModuleSheaf k X))}
    {P Q : t.heart.FullSubcategory} (f : P ⟶ Q)
    (hf : (restrictCompl k (b : Closeds X)).map f.hom = 0) {x : X} (hx : x ∉ (b : Closeds X))
    (i : ℤ) : IsZero ((stalkHomology k x i).obj (Abelian.image f).obj) := by
  have := h𝒞.finite
  let a := h𝒞.index x
  have h0 : ∀ y ∈ part h𝒞.index a, y ∉ (b : Closeds X) := fun y hy hyb => hx <| by
    have h2 : h𝒞.index y ≤ b := h𝒞.index_le_iff.2 hyb
    rw [mem_part.1 hy] at h2
    exact h𝒞.index_le_iff.1 h2
  have h1 : (derivedRestrictClosed k (part h𝒞.index a)).map f.hom = 0 :=
    restrictClosed_map_eq_zero (K := P.obj) (L := Q.obj) (f := f.hom) h0 hf
  have h2 := isZero_partComplex_image h𝒞.index a f h1
  have hx : x ∈ part h𝒞.index a := rfl
  exact (isZero_stalkHomology_restrictClosed_iff hx _ _).1 (isZero_iff_stalkHomology.1 h2 x i)

/-- **The perverse t-structure for a finite family of open and closed sets.** -/
noncomputable def ofIsFiniteClopen :
    PerverseTStructure 𝒞 (𝟭 (DerivedCategory (ModuleSheaf k X))) :=
  have := h𝒞.finite
  { t := partTStructure k h𝒞.index fun a => 𝒞.dim a
    isLE_iff _ _ := partTStructure_isLE_iff.trans (supportLE_iff_of_isFiniteClopen h𝒞).symm
    supp_image _ _ _ f hf i _ hx := isZero_stalk_image h𝒞 f hf hx i }

/-! ### Extension of morphisms -/

instance full_toClosed_part {ι : Type v} [Finite ι] (σ : LocallyConstant X ι) (i : ι) :
    (toClosed k (part σ i)).Full where
  map_surjective {K L} g := by
    let adj := closedAdj k (part σ i)
    let S := (pushforward k (closedIncl (part σ i))).mapDerivedCategory
    let f : K ⟶ L := toPart σ K i ≫ S.map g ≫ ofPart σ L i
    refine ⟨f, (adj.homEquiv _ _).injective ?_⟩
    rw [adj.homEquiv_unit, adj.homEquiv_unit]
    refine (toDerivedRestrictClosed_naturality (part σ i) f).symm.trans ?_
    simp only [f, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact (congrArg (S.map g ≫ ·) (ofPart_toPart σ L i)).trans (Category.comp_id _)

/-- The restriction to an open and closed subset is full on complexes. -/
theorem full_restrictCompl (Z : Closeds X) (hZ : IsOpen (Z : Set X)) :
    (restrictCompl k Z).Full := by
  classical
  let σ : LocallyConstant X (Fin 2) := LocallyConstant.ofIsClopen (U := (Z : Set X)ᶜ)
    ⟨hZ.isClosed_compl, Z.isClosed.isOpen_compl⟩
  let W := part σ 0
  have hW (x : X) : x ∈ W ↔ x ∉ Z := by
    change σ x = 0 ↔ _
    by_cases hx : x ∈ Z <;> simp [σ, LocallyConstant.ofIsClopen, hx]
  -- the restriction to `W` is the restriction to the complement and an equivalence
  let a : TopCat.of W ⟶ TopCat.of Z.compl :=
    TopCat.ofHom ⟨fun z => ⟨z, (hW z).1 z.2⟩, by fun_prop⟩
  let b : TopCat.of Z.compl ⟶ TopCat.of W :=
    TopCat.ofHom ⟨fun z => ⟨z, (hW z).2 z.2⟩, by fun_prop⟩
  let e : restrictCompl k Z ⋙ (pullback k a).mapDerivedCategory ≅ toClosed k W :=
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategory (pullbackComp k a (openIncl Z.compl)).symm
  let e' : (pullback k a).mapDerivedCategory ⋙ (pullback k b).mapDerivedCategory ≅ 𝟭 _ :=
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategory ((pullbackComp k b a).symm ≪≫ pullbackId k _) ≪≫
        Functor.mapDerivedCategoryIdIso _
  have : (pullback k a).mapDerivedCategory.Faithful := Functor.Faithful.of_comp_iso e'
  exact Functor.Full.of_comp_faithful_iso e

theorem hasExtensions_ofIsFiniteClopen : (ofIsFiniteClopen (k := k) h𝒞).HasExtensions := by
  intro a b hb P Q _ _ g
  have := full_restrictCompl (k := k) (b : Closeds X) (h𝒞.isOpen b)
  obtain ⟨f, hf⟩ := (restrictCompl k (b : Closeds X)).map_surjective g
  exact ⟨ObjectProperty.homMk f, hf⟩

/-! ### The decomposition by strict support -/

variable {h𝒞}

/-- The part of `X` that belongs to the set `a` of the family: the points of `a` that lie in no
smaller set of the family. -/
noncomputable abbrev _root_.ClosedFamily.IsFiniteClopen.stratum (h𝒞 : 𝒞.IsFiniteClopen)
    (a : 𝒞.sets) : Closeds X := part h𝒞.index a

theorem ofIsFiniteClopen_isLE_iff {K : DerivedCategory (ModuleSheaf k X)} {n : ℤ} :
    (ofIsFiniteClopen h𝒞).t.IsLE K n ↔
      ∀ x j, n - 𝒞.dim (h𝒞.index x) < j → IsZero ((stalkHomology k x j).obj K) :=
  have := h𝒞.finite
  partTStructure_isLE_iff (σ := h𝒞.index) (c := fun a => 𝒞.dim a)

theorem ofIsFiniteClopen_isGE_iff {K : DerivedCategory (ModuleSheaf k X)} {n : ℤ} :
    (ofIsFiniteClopen h𝒞).t.IsGE K n ↔
      ∀ x j, j < n - 𝒞.dim (h𝒞.index x) → IsZero ((stalkHomology k x j).obj K) :=
  have := h𝒞.finite
  partTStructure_isGE_iff (σ := h𝒞.index) (c := fun a => 𝒞.dim a)

theorem isZero_partComplex_iff {ι : Type v} {σ : LocallyConstant X ι} {i : ι}
    {K : DerivedCategory (ModuleSheaf k X)} : IsZero (partComplex σ K i) ↔
      ∀ x n, σ x = i → IsZero ((stalkHomology k x n).obj K) := by
  rw [isZero_iff_stalkHomology]
  refine forall₂_congr fun x n => ⟨fun h hx => ?_, fun h => ?_⟩
  · exact (isZero_stalkHomology_restrictClosed_iff (mem_part.2 hx) K n).1 h
  · by_cases hx : σ x = i
    · exact (isZero_stalkHomology_restrictClosed_iff (mem_part.2 hx) K n).2 (h hx)
    · exact isZero_stalkHomology_restrictClosed (mem_part.not.2 hx) K n

private theorem heart_partComplex (P : (ofIsFiniteClopen (k := k) h𝒞).Perv) (a : 𝒞.sets) :
    (ofIsFiniteClopen (k := k) h𝒞).t.heart (partComplex h𝒞.index P.obj a) := by
  obtain ⟨h1, h2⟩ := (TStructure.mem_heart_iff _ _).1 P.property
  have key (x : X) (j : ℤ) (h : IsZero ((stalkHomology k x j).obj P.obj)) :
      IsZero ((stalkHomology k x j).obj (partComplex h𝒞.index P.obj a)) := by
    by_cases hx : x ∈ part h𝒞.index a
    · exact (isZero_stalkHomology_restrictClosed_iff hx _ j).2 h
    · exact isZero_stalkHomology_restrictClosed hx _ j
  exact (TStructure.mem_heart_iff _ _).2
    ⟨ofIsFiniteClopen_isLE_iff.2 fun x j hj => key x j (ofIsFiniteClopen_isLE_iff.1 h1 x j hj),
      ofIsFiniteClopen_isGE_iff.2 fun x j hj => key x j (ofIsFiniteClopen_isGE_iff.1 h2 x j hj)⟩

/-- The part of a perverse sheaf over the stratum of `a`. -/
noncomputable def partPerv (P : (ofIsFiniteClopen (k := k) h𝒞).Perv) (a : 𝒞.sets) :
    (ofIsFiniteClopen (k := k) h𝒞).Perv :=
  ⟨partComplex h𝒞.index P.obj a, heart_partComplex P a⟩

theorem hasStrictSupport_partPerv (P : (ofIsFiniteClopen (k := k) h𝒞).Perv) (a : 𝒞.sets) :
    (ofIsFiniteClopen (k := k) h𝒞).supports.HasStrictSupport (partPerv P a) a := by
  have := h𝒞.finite
  refine SupportFamily.hasStrictSupport_iff.2 ⟨fun i x hx => ?_, fun b hb Y hY => ?_⟩
  · refine isZero_stalkHomology_restrictClosed (Z := part h𝒞.index a) (fun h => hx ?_) P.obj i
    exact h𝒞.index_le_iff.1 (mem_part.1 h).le
  · -- over every stratum one of the two complexes is zero
    have h1 (c : 𝒞.sets) : IsZero (partComplex h𝒞.index Y.obj c) ∨
        IsZero (partComplex h𝒞.index (partPerv P a).obj c) := by
      obtain rfl | hc := eq_or_ne c a
      · exact .inl (isZero_partComplex_iff.2 fun x n hx => hY n x fun hxb =>
          (hx ▸ h𝒞.index_le_iff.2 hxb).not_gt hb)
      · exact .inr (isZero_partComplex_iff.2 fun x n hx =>
          isZero_stalkHomology_restrictClosed (fun h => hc (hx.symm.trans h)) P.obj n)
    exact ⟨fun f => ObjectProperty.hom_ext _ (eq_zero_of_restrictClosed_part_map (σ := h𝒞.index)
        fun c => (h1 c).elim (fun h => h.eq_of_src _ _) fun h => h.eq_of_tgt _ _),
      fun f => ObjectProperty.hom_ext _ (eq_zero_of_restrictClosed_part_map (σ := h𝒞.index)
        fun c => (h1 c).elim (fun h => h.eq_of_tgt _ _) fun h => h.eq_of_src _ _)⟩

open Classical in
/-- **Every perverse sheaf has a decomposition by strict support.** The summand with the strict
support `a` is the part over the stratum of `a`. -/
noncomputable def decomposition (P : (ofIsFiniteClopen (k := k) h𝒞).Perv) :
    (ofIsFiniteClopen (k := k) h𝒞).supports.Decomposition P :=
  have := h𝒞.finite
  have := Fintype.ofFinite 𝒞.sets
  { support := Finset.univ.filter fun a => (h𝒞.stratum a : Set X).Nonempty
    obj := partPerv P
    ι a := ObjectProperty.homMk (ofPart h𝒞.index P.obj a)
    π a := ObjectProperty.homMk (toPart h𝒞.index P.obj a)
    hasStrictSupport := hasStrictSupport_partPerv P
    ι_π_self a := ObjectProperty.hom_ext _ (ofPart_toPart h𝒞.index P.obj a)
    total := by
      refine (ofIsFiniteClopen (k := k) h𝒞).t.heart.ι.map_injective ?_
      rw [Functor.map_sum]
      refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_)
        (sum_toPart_ofPart h𝒞.index P.obj)
      have h1 : IsZero (partComplex h𝒞.index P.obj a) := isZero_partComplex_iff.2 fun x n hx =>
        absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, x, hx⟩) ha
      exact (congrArg (· ≫ _) (h1.eq_of_tgt _ 0)).trans zero_comp }

/-! ### The cohomology of a complex -/

/-- The restriction of `H^n(F)` to a stratum. -/
theorem nonempty_toClosed_coh_iso (F : DerivedCategory (ModuleSheaf k X)) (n : ℤ) (a : 𝒞.sets) :
    Nonempty ((toClosed k (h𝒞.stratum a)).obj ((ofIsFiniteClopen h𝒞).coh F n).obj ≅
      ((TStructure.t.coh (n + -(𝒞.dim a : ℤ))).obj ((toClosed k (h𝒞.stratum a)).obj F))⟦n⟧) := by
  let p := ofIsFiniteClopen (k := k) h𝒞
  let J := toClosed k (h𝒞.stratum a)
  have key (K : DerivedCategory (ModuleSheaf k X)) (z : TopCat.of (h𝒞.stratum a)) (j : ℤ)
      (h : IsZero ((stalkHomology k (z : X) j).obj K)) :
      IsZero ((stalkHomology k z j).obj (J.obj K)) :=
    h.of_iso ((pullbackStalkHomologyIso (closedIncl (h𝒞.stratum a)) z j).app K)
  obtain ⟨e⟩ := TStructure.nonempty_coh_obj_iso (t := p.t) (t' := TStructure.t) J
    (r := -(𝒞.dim a : ℤ))
    (fun K m hK => (DerivedCategory.isLE_iff _ _).2 fun j hj => (isZero_iff_stalk _).2 fun z =>
      key K z j (ofIsFiniteClopen_isLE_iff.1 hK z j (by rw [mem_part.1 z.2]; lia)))
    (fun K m hK => (DerivedCategory.isGE_iff _ _).2 fun j hj => (isZero_iff_stalk _).2 fun z =>
      key K z j (ofIsFiniteClopen_isGE_iff.1 hK z j (by rw [mem_part.1 z.2]; lia))) F n
  let := p.t.hasHeartFullSubcategory
  exact ⟨J.mapIso ((p.t.shiftHeartCohCompιHeart p.Perv n).app F) ≪≫ (J.commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso e.symm⟩

/-- The summand of `H^n(F)` with the support `a` is zero if the homology sheaves of `F` are zero on
the stratum of `a`. So the supports of `F` are given by the homology sheaves. -/
theorem hasSupportsIn_ofIsFiniteClopen {F : DerivedCategory (ModuleSheaf k X)} {S : Set 𝒞.sets}
    (hS : ∀ a ∉ S, ∀ x ∈ h𝒞.stratum a, ∀ n, IsZero ((stalkHomology k x n).obj F)) :
    (ofIsFiniteClopen h𝒞).HasSupportsIn F S := fun n => by
  refine ⟨decomposition _, fun a ha => ?_⟩
  obtain ⟨e⟩ := nonempty_toClosed_coh_iso (h𝒞 := h𝒞) F n a
  have h1 : IsZero ((toClosed k (h𝒞.stratum a)).obj F) := isZero_iff_stalkHomology.2 fun z j =>
    (hS a ha z z.2 j).of_iso ((pullbackStalkHomologyIso (closedIncl (h𝒞.stratum a)) z j).app F)
  have h2 := ((TStructure.t.coh _ ⋙ shiftFunctor _ n).map_isZero h1).of_iso e
  exact IsZero.of_full_of_faithful_of_isZero (ofIsFiniteClopen (k := k) h𝒞).t.heart.ι _
    ((pushforward k (closedIncl (h𝒞.stratum a))).mapDerivedCategory.map_isZero h2)

/-- The largest set of the family that is smaller than `a`. -/
private theorem exists_lt {a : 𝒞.sets} (h𝒞 : 𝒞.IsFiniteClopen)
    (ha : (h𝒞.stratum a : Set X).Nonempty) :
    ∃ b < a, ∀ x ∈ (a : Closeds X), x ∉ (b : Closeds X) → x ∈ h𝒞.stratum a := by
  classical
  have := h𝒞.finite
  have := Fintype.ofFinite 𝒞.sets
  obtain ⟨x, hx⟩ := ha
  let b := (Finset.univ.filter (· < a)).sup id
  have hb : b ≤ a := Finset.sup_le fun c hc => (Finset.mem_filter.1 hc).2.le
  have h1 : x ∉ (b : Closeds X) := by
    refine Finset.sup_induction (p := fun c : 𝒞.sets => x ∉ (c : Closeds X)) (fun h => h)
      (fun c hc d hd h => h.elim hc hd) fun c hc hxc => ?_
    exact (Finset.mem_filter.1 hc).2.not_ge ((mem_part.1 hx).ge.trans (h𝒞.index_le_iff.2 hxc))
  refine ⟨b, lt_of_le_of_ne hb fun h => h1 (h ▸ h𝒞.index_le_iff.1 (mem_part.1 hx).le),
    fun y hy hy' => mem_part.2 (by_contra fun h => hy' ?_)⟩
  have h2 : h𝒞.index y < a := lt_of_le_of_ne (h𝒞.index_le_iff.2 hy) h
  exact h𝒞.index_le_iff.1 (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩))

/-- Let the stratum of `a` be connected and not empty, and let the homology sheaves of `F` be local
systems on it. Then the summand of `H^n(F)` with the support `a` is generically a local system. -/
theorem isGenericLocalSystem_partPerv {F : DerivedCategory (ModuleSheaf k X)} {a : 𝒞.sets}
    (ha : (h𝒞.stratum a : Set X).Nonempty) (hconn : IsPreconnected (h𝒞.stratum a : Set X))
    (hF : ∀ n, IsLocalSystemOn (h𝒞.stratum a : Set X) ((homologyFunctor _ n).obj F)) (n : ℤ) :
    (ofIsFiniteClopen h𝒞).IsGenericLocalSystem
      (partPerv ((ofIsFiniteClopen h𝒞).coh F n) a) a := by
  obtain ⟨b, hb, hb'⟩ := exists_lt h𝒞 ha
  have h1 : ((a : Closeds X) : Set X) \ (b : Closeds X) = h𝒞.stratum a :=
    Set.Subset.antisymm (fun x hx => hb' x hx.1 hx.2) fun x hx =>
      ⟨h𝒞.index_le_iff.1 (mem_part.1 hx).le, fun hxb =>
        ((mem_part.1 hx).ge.trans (h𝒞.index_le_iff.2 hxb)).not_gt hb⟩
  let P := (ofIsFiniteClopen (k := k) h𝒞).coh F n
  obtain ⟨hP, hP'⟩ := (TStructure.mem_heart_iff _ _).1 P.property
  refine ⟨b, hb, h1 ▸ hconn, fun i hi x hx => ?_, ?_⟩
  · by_cases hxa : x ∈ h𝒞.stratum a
    · refine (isZero_stalkHomology_restrictClosed_iff hxa P.obj i).2 ?_
      have hxa' : h𝒞.index x = a := hxa
      obtain hi | hi := lt_or_gt_of_ne hi
      · exact ofIsFiniteClopen_isGE_iff.1 hP' x i (by rw [hxa']; lia)
      · exact ofIsFiniteClopen_isLE_iff.1 hP x i (by rw [hxa']; lia)
    · exact isZero_stalkHomology_restrictClosed hxa P.obj i
  · refine IsLocalSystemOn.mono ?_ h1.le
    let J := toClosed k (h𝒞.stratum a)
    let d : ℤ := 𝒞.dim a
    obtain ⟨e⟩ := nonempty_toClosed_coh_iso (h𝒞 := h𝒞) F n a
    obtain ⟨e'⟩ := nonempty_coh_iso (n + -d) (J.obj F)
    let H := homologyFunctor (ModuleSheaf k (TopCat.of (h𝒞.stratum a)))
    let u : (pullback k (closedIncl (h𝒞.stratum a))).obj ((homologyFunctor _ (-d)).obj
        (partComplex h𝒞.index P.obj a)) ≅
        (pullback k (closedIncl (h𝒞.stratum a))).obj ((homologyFunctor _ (n + -d)).obj F) :=
      (((pullback k (closedIncl (h𝒞.stratum a))).mapDerivedCategoryHomologyIso (-d)).app _).symm ≪≫
      (H (-d)).mapIso (asIso ((closedAdj k (h𝒞.stratum a)).counit.app (J.obj P.obj)) ≪≫ e) ≪≫
      ((homologyFunctor _ 0).shiftIso n (-d) (n + -d) rfl).app _ ≪≫
      (H (n + -d)).mapIso e' ≪≫ (singleFunctorCompHomologyFunctorIso _ (n + -d)).app _ ≪≫
      ((pullback k (closedIncl (h𝒞.stratum a))).mapDerivedCategoryHomologyIso (n + -d)).app F
    exact IsLocalSystem.of_iso (hF (n + -d)) u.symm

/-- **Local systems on the strata.** Let the strata be connected, and let the homology sheaves of
`F` be local systems on every stratum. Then `F` is strictly decomposable. -/
theorem isStrictlyDecomposable_ofIsFiniteClopen {F : DerivedCategory (ModuleSheaf k X)}
    (hconn : ∀ a, IsPreconnected (h𝒞.stratum a : Set X))
    (hF : ∀ a n, IsLocalSystemOn (h𝒞.stratum a : Set X) ((homologyFunctor _ n).obj F)) :
    (ofIsFiniteClopen h𝒞).IsStrictlyDecomposable F := fun n => by
  classical
  exact ⟨decomposition _, fun a ha =>
    isGenericLocalSystem_partPerv (Finset.mem_filter.1 ha).2 (hconn a) (hF a) n⟩

end PerverseTStructure
