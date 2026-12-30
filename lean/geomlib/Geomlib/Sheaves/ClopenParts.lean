/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.PerverseTStructure
import Geomlib.Sheaves.ClosedRestriction
import Geomlib.Sheaves.DerivedAdjunction
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Complexes of sheaves on a finite disjoint union

Let `X` be the disjoint union of finitely many open subsets, given by a locally constant function
`σ : X → ι` with values in a finite set. We show that a complex of sheaves on `X` is the direct sum
of its parts, and that shifted standard t-structures on the parts define a t-structure on `X`.

## Main definitions

* `ModuleSheaf.part σ i`: the part of `X` on which `σ` has the value `i`.
* `ModuleSheaf.stalkHomology k x n`: the stalk at `x` of the homology sheaf in degree `n`.
* `ModuleSheaf.derivedRestrictClosed k Z`: the restriction of a complex to a closed subset, extended
  by zero, and `ModuleSheaf.toDerivedRestrictClosed Z K`, the restriction map.
* `ModuleSheaf.toPart σ K i`, `ModuleSheaf.ofPart σ K i`: the projection to a part of `K` and the
  inclusion of the part.
* `ModuleSheaf.partTStructure k σ c`: the t-structure that is, on the part `i`, the standard
  t-structure shifted by `c i`.

## Main results

* `ModuleSheaf.isIso_lift_toPart`: a complex is the direct sum of its parts.
* `ModuleSheaf.ofPart_naturality`: the decomposition is natural.
* `ModuleSheaf.partTStructure_isLE_iff`, `ModuleSheaf.partTStructure_isGE_iff`: the objects in
  degrees `≤ n` and `≥ n`.
-/

open CategoryTheory Limits Pretriangulated Triangulated TopologicalSpace DerivedCategory

universe w v u

namespace ModuleSheaf

section

variable {X : TopCat.{u}} {ι : Type v} (σ : LocallyConstant X ι)

/-- The part of `X` on which the locally constant function `σ` has the value `i`. -/
def part (i : ι) : Closeds X := ⟨σ ⁻¹' {i}, σ.isLocallyConstant.isClosed_fiber i⟩

variable {σ} in
@[simp]
theorem mem_part {i : ι} {x : X} : x ∈ part σ i ↔ σ x = i := Iff.rfl

end

variable {k : Type u} [Field k] {X : TopCat.{u}}
  [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]

/-! ### The stalks of the homology sheaves -/

/-- The stalk at `x` of the homology sheaf in degree `n`. -/
noncomputable abbrev stalkHomology (k : Type u) [Field k] {X : TopCat.{u}}
    [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)] (x : X) (n : ℤ) :
    DerivedCategory (ModuleSheaf k X) ⥤ ModuleCat.{u} k :=
  homologyFunctor (ModuleSheaf k X) n ⋙ stalk k x

theorem isZero_iff_stalkHomology {K : DerivedCategory (ModuleSheaf k X)} :
    IsZero K ↔ ∀ x n, IsZero ((stalkHomology k x n).obj K) := by
  rw [isZero_iff_homology]
  exact ⟨fun h x n => (stalk k x).map_isZero (h n), fun h n => (isZero_iff_stalk _).2 (h · n)⟩

theorem isIso_iff_stalkHomology {K L : DerivedCategory (ModuleSheaf k X)} {f : K ⟶ L} :
    IsIso f ↔ ∀ x n, IsIso ((stalkHomology k x n).map f) := by
  rw [isIso_iff]
  simp_rw [isIso_iff_stalk]
  exact forall_comm

/-- The stalks of the homology sheaves of an inverse image. -/
noncomputable def pullbackStalkHomologyIso {Y : TopCat.{u}} (f : Y ⟶ X) (y : Y) (n : ℤ) :
    (pullback k f).mapDerivedCategory ⋙ stalkHomology k y n ≅ stalkHomology k (f y) n :=
  Functor.isoWhiskerRight ((pullback k f).mapDerivedCategoryHomologyIso n) (stalk k y) ≪≫
    Functor.isoWhiskerLeft (homologyFunctor (ModuleSheaf k X) n) (pullbackStalkIso k f y)

/-! ### The restriction of a complex to a closed subset -/

section Restrict

variable (Z : Closeds X)

variable (k) in
/-- The restriction of complexes to a closed subset. -/
noncomputable abbrev toClosed :
    DerivedCategory (ModuleSheaf k X) ⥤ DerivedCategory (ModuleSheaf k (TopCat.of Z)) :=
  (pullback k (closedIncl Z)).mapDerivedCategory

variable (k) in
/-- The restriction of a complex to a closed subset, extended by zero. -/
noncomputable abbrev derivedRestrictClosed :
    DerivedCategory (ModuleSheaf k X) ⥤ DerivedCategory (ModuleSheaf k X) :=
  toClosed k Z ⋙ (pushforward k (closedIncl Z)).mapDerivedCategory

variable (k) in
/-- The restriction to a closed subset is left adjoint to the extension by zero. -/
noncomputable def closedAdj :
    toClosed k Z ⊣ (pushforward k (closedIncl Z)).mapDerivedCategory :=
  (adj k (closedIncl Z)).mapDerivedCategory

instance : IsIso (closedAdj k Z).counit := by
  have h : IsIso (adj k (closedIncl Z)).counit := (NatTrans.isIso_iff_isIso_app _).2 fun K =>
    isIso_counit_app (isClosedEmbedding_closedIncl Z) K
  exact inferInstanceAs (IsIso (adj k (closedIncl Z)).mapDerivedCategory.counit)

/-- The restriction map `K ⟶ K^Z` for complexes. -/
noncomputable def toDerivedRestrictClosed (K : DerivedCategory (ModuleSheaf k X)) :
    K ⟶ (derivedRestrictClosed k Z).obj K :=
  (closedAdj k Z).unit.app K

@[reassoc]
theorem toDerivedRestrictClosed_naturality {K L : DerivedCategory (ModuleSheaf k X)} (f : K ⟶ L) :
    f ≫ toDerivedRestrictClosed Z L =
      toDerivedRestrictClosed Z K ≫ (derivedRestrictClosed k Z).map f :=
  (closedAdj k Z).unit.naturality f

variable {Z}

theorem isZero_stalkHomology_restrictClosed {x : X} (hx : x ∉ Z)
    (K : DerivedCategory (ModuleSheaf k X)) (n : ℤ) :
    IsZero ((stalkHomology k x n).obj ((derivedRestrictClosed k Z).obj K)) := by
  have h := supportedOn_pushforward (isClosedEmbedding_closedIncl Z)
    ((homologyFunctor _ n).obj ((toClosed k Z).obj K)) x (by rwa [range_closedIncl])
  exact h.of_iso ((stalk k x).mapIso
    (((pushforward k (closedIncl Z)).mapDerivedCategoryHomologyIso n).app _))

theorem isIso_stalkHomology_toDerivedRestrictClosed {x : X} (hx : x ∈ Z)
    (K : DerivedCategory (ModuleSheaf k X)) (n : ℤ) :
    IsIso ((stalkHomology k x n).map (toDerivedRestrictClosed Z K)) := by
  have h1 : IsIso ((toClosed k Z).map (toDerivedRestrictClosed Z K)) := by
    have h2 : (toClosed k Z).map (toDerivedRestrictClosed Z K) ≫
        (closedAdj k Z).counit.app ((toClosed k Z).obj K) = 𝟙 _ :=
      (closedAdj k Z).left_triangle_components K
    have : IsIso ((toClosed k Z).map (toDerivedRestrictClosed Z K) ≫
        (closedAdj k Z).counit.app ((toClosed k Z).obj K)) := h2 ▸ IsIso.id _
    exact IsIso.of_isIso_comp_right _ ((closedAdj k Z).counit.app ((toClosed k Z).obj K))
  let z : TopCat.of Z := ⟨x, hx⟩
  exact (NatIso.isIso_map_iff (pullbackStalkHomologyIso (closedIncl Z) z n) _).1
    ((stalkHomology k z n).map_isIso ((toClosed k Z).map (toDerivedRestrictClosed Z K)))

/-- The stalks of the restriction to `Z` at the points of `Z`. -/
theorem isZero_stalkHomology_restrictClosed_iff {x : X} (hx : x ∈ Z)
    (K : DerivedCategory (ModuleSheaf k X)) (n : ℤ) :
    IsZero ((stalkHomology k x n).obj ((derivedRestrictClosed k Z).obj K)) ↔
      IsZero ((stalkHomology k x n).obj K) :=
  have := isIso_stalkHomology_toDerivedRestrictClosed hx K n
  (asIso ((stalkHomology k x n).map (toDerivedRestrictClosed Z K))).isZero_iff.symm

end Restrict

/-! ### The decomposition of a complex -/

section Part

private theorem isZero_map_biproduct {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {J : Type*} [Finite J] {Y : J → C} [HasBiproduct Y]
    (h : ∀ j, IsZero (F.obj (Y j))) : IsZero (F.obj (⨁ Y)) := by
  have := Fintype.ofFinite J
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biproduct.total, Functor.map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [F.map_comp, (h j).eq_of_tgt (F.map _) 0, zero_comp]

variable {ι : Type v} (σ : LocallyConstant X ι) (K : DerivedCategory (ModuleSheaf k X))

/-- The part of a complex over the part `i` of `X`. -/
noncomputable abbrev partComplex (i : ι) : DerivedCategory (ModuleSheaf k X) :=
  (derivedRestrictClosed k (part σ i)).obj K

/-- The projection of a complex to its part over `part σ i`. -/
noncomputable abbrev toPart (i : ι) : K ⟶ partComplex σ K i :=
  toDerivedRestrictClosed (part σ i) K

variable [Finite ι]

/-- **A complex is the direct sum of its parts.** -/
instance isIso_lift_toPart : IsIso (biproduct.lift (toPart σ K)) := by
  classical
  have := Fintype.ofFinite ι
  refine isIso_iff_stalkHomology.2 fun x n => ?_
  let Φ := stalkHomology k x n
  let i := σ x
  have h0 (j : ι) (hj : j ≠ i) : Φ.map (biproduct.π (partComplex σ K) j) = 0 :=
    (isZero_stalkHomology_restrictClosed (Z := part σ j) (fun h => hj h.symm) K n).eq_of_tgt _ _
  have h1 : IsIso (Φ.map (biproduct.π (partComplex σ K) i)) := by
    refine ⟨Φ.map (biproduct.ι (partComplex σ K) i), ?_, ?_⟩
    · rw [← Φ.map_comp, ← Φ.map_id, ← biproduct.total, Functor.map_sum]
      refine Eq.symm (Finset.sum_eq_single i (fun j _ hj => ?_)
        fun h => absurd (Finset.mem_univ i) h)
      rw [Φ.map_comp, h0 j hj, zero_comp]
    · rw [← Φ.map_comp, biproduct.ι_π_self, Φ.map_id]
  have h2 : IsIso (Φ.map (biproduct.lift (toPart σ K)) ≫
      Φ.map (biproduct.π (partComplex σ K) i)) := by
    rw [← Φ.map_comp, biproduct.lift_π]
    exact isIso_stalkHomology_toDerivedRestrictClosed (mem_part.2 rfl) K n
  exact IsIso.of_isIso_comp_right _ (Φ.map (biproduct.π (partComplex σ K) i))

/-- The inclusion of the part of a complex over `part σ i`. -/
noncomputable def ofPart (i : ι) : partComplex σ K i ⟶ K :=
  biproduct.ι (partComplex σ K) i ≫ inv (biproduct.lift (toPart σ K))

@[reassoc]
private theorem ofPart_lift (i : ι) :
    ofPart σ K i ≫ biproduct.lift (toPart σ K) = biproduct.ι (partComplex σ K) i := by
  simp [ofPart]

@[reassoc (attr := simp)]
theorem ofPart_toPart (i : ι) : ofPart σ K i ≫ toPart σ K i = 𝟙 _ := by
  rw [← biproduct.lift_π (toPart σ K) i, ofPart_lift_assoc, biproduct.ι_π_self]

theorem ofPart_toPart_of_ne {i j : ι} (h : i ≠ j) : ofPart σ K i ≫ toPart σ K j = 0 := by
  classical
  rw [← biproduct.lift_π (toPart σ K) j, ofPart_lift_assoc, biproduct.ι_π_ne _ h]

theorem sum_toPart_ofPart [Fintype ι] : ∑ i, toPart σ K i ≫ ofPart σ K i = 𝟙 K := by
  rw [← cancel_mono (biproduct.lift (toPart σ K)), Preadditive.sum_comp]
  simp only [Category.assoc, ofPart_lift]
  rw [Category.id_comp, ← biproduct.lift_eq]

variable {K} {L : DerivedCategory (ModuleSheaf k X)}

@[reassoc]
theorem ofPart_naturality (f : K ⟶ L) (i : ι) :
    (derivedRestrictClosed k (part σ i)).map f ≫ ofPart σ L i = ofPart σ K i ≫ f := by
  classical
  rw [← cancel_mono (biproduct.lift (toPart σ L))]
  refine biproduct.hom_ext _ _ fun j => ?_
  simp only [Category.assoc, biproduct.lift_π]
  rw [toDerivedRestrictClosed_naturality (part σ j) f]
  obtain rfl | hj := eq_or_ne i j
  · rw [ofPart_toPart, ofPart_toPart_assoc, Category.comp_id]
  · rw [ofPart_toPart_of_ne _ _ hj, reassoc_of% ofPart_toPart_of_ne σ K hj, comp_zero, zero_comp]

variable {σ} in
/-- A morphism is zero if its parts are zero. -/
theorem eq_zero_of_restrictClosed_part_map {f : K ⟶ L}
    (h : ∀ i, (derivedRestrictClosed k (part σ i)).map f = 0) : f = 0 := by
  have := Fintype.ofFinite ι
  rw [← Category.id_comp f, ← sum_toPart_ofPart σ K, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Category.assoc, ← ofPart_naturality, h, zero_comp, comp_zero]

/-! ### The t-structure -/

section TStructure

variable (k) (c : ι → ℤ)

/-- **The t-structure for a disjoint union.** Let `X` be a finite disjoint union of open subsets
`X_i`. The complexes in degrees `≤ n` are those whose homology sheaves are zero on `X_i` in the
degrees `> n - c i`, and similarly for `≥ n`. -/
noncomputable def partTStructure : TStructure (DerivedCategory (ModuleSheaf k X)) where
  le n K := ∀ x j, n - c (σ x) < j → IsZero ((stalkHomology k x j).obj K)
  ge n K := ∀ x j, j < n - c (σ x) → IsZero ((stalkHomology k x j).obj K)
  le_isClosedUnderIsomorphisms n :=
    ⟨fun e h x j hj => (h x j hj).of_iso ((stalkHomology k x j).mapIso e.symm)⟩
  ge_isClosedUnderIsomorphisms n :=
    ⟨fun e h x j hj => (h x j hj).of_iso ((stalkHomology k x j).mapIso e.symm)⟩
  le_shift n a n' h K hK x j hj := (hK x (j + a) (by lia)).of_iso ((stalk k x).mapIso
    (((homologyFunctor (ModuleSheaf k X) 0).shiftIso a j (j + a) (add_comm a j)).app K))
  ge_shift n a n' h K hK x j hj := (hK x (j + a) (by lia)).of_iso ((stalk k x).mapIso
    (((homologyFunctor (ModuleSheaf k X) 0).shiftIso a j (j + a) (add_comm a j)).app K))
  zero' K L f hK hL := by
    refine eq_zero_of_restrictClosed_part_map (σ := σ) fun i => ?_
    have h1 : TStructure.t.IsLE (partComplex σ K i) (0 - c i) :=
      (DerivedCategory.isLE_iff _ _).2 fun j hj => (isZero_iff_stalk _).2 fun x => by
        by_cases hx : σ x = i
        · exact (isZero_stalkHomology_restrictClosed_iff hx K j).2 (hK x j (hx ▸ hj))
        · exact isZero_stalkHomology_restrictClosed hx K j
    have h2 : TStructure.t.IsGE (partComplex σ L i) (1 - c i) :=
      (DerivedCategory.isGE_iff _ _).2 fun j hj => (isZero_iff_stalk _).2 fun x => by
        by_cases hx : σ x = i
        · exact (isZero_stalkHomology_restrictClosed_iff hx L j).2 (hL x j (hx ▸ hj))
        · exact isZero_stalkHomology_restrictClosed hx L j
    exact TStructure.t.zero _ (0 - c i) (1 - c i)
  le_zero_le K hK x j hj := hK x j (by lia)
  ge_one_le K hK x j hj := hK x j (by lia)
  exists_triangle_zero_one A := by
    let T (i : ι) := (derivedRestrictClosed k (part σ i)).mapTriangle.obj
      ((TStructure.t.triangleLEGE (0 - c i) (1 - c i) (by ring)).obj A)
    have hT (i : ι) : T i ∈ distTriang _ := (derivedRestrictClosed k (part σ i)).map_distinguished
      _ (TStructure.t.triangleLEGE_distinguished _ _ _ A)
    let e : A ≅ ∏ᶜ fun i => (T i).obj₂ :=
      asIso (biproduct.lift (toPart σ A)) ≪≫ biproduct.isoProduct _
    have key (Y : ι → DerivedCategory (ModuleSheaf k X)) (x : X) (j : ℤ)
        (h : IsZero ((stalkHomology k x j).obj (Y (σ x)))) :
        IsZero ((stalkHomology k x j).obj (∏ᶜ fun i => partComplex σ (Y i) i)) := by
      refine IsZero.of_iso (isZero_map_biproduct _ fun i => ?_)
        ((stalkHomology k x j).mapIso (biproduct.isoProduct _).symm)
      by_cases hx : σ x = i
      · exact (isZero_stalkHomology_restrictClosed_iff hx _ j).2 (hx ▸ h)
      · exact isZero_stalkHomology_restrictClosed hx _ j
    refine ⟨_, _, fun x j hj => key (fun i => (TStructure.t.truncLE (0 - c i)).obj A) x j ?_,
      fun x j hj => key (fun i => (TStructure.t.truncGE (1 - c i)).obj A) x j ?_,
      (productTriangle T).mor₁ ≫ e.inv, e.hom ≫ (productTriangle T).mor₂,
      (productTriangle T).mor₃, isomorphic_distinguished _
        (productTriangle_distinguished T hT) _
        (Triangle.isoMk _ _ (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp))⟩
    · exact (stalk k x).map_isZero ((DerivedCategory.isLE_iff _ _).1
        (inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE _).obj A) _)) j hj)
    · exact (stalk k x).map_isZero ((DerivedCategory.isGE_iff _ _).1
        (inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE _).obj A) _)) j hj)

variable {k σ c} {n : ℤ}

theorem partTStructure_isLE_iff : (partTStructure k σ c).IsLE K n ↔
    ∀ x j, n - c (σ x) < j → IsZero ((stalkHomology k x j).obj K) :=
  ⟨fun h => h.le, fun h => ⟨h⟩⟩

theorem partTStructure_isGE_iff : (partTStructure k σ c).IsGE K n ↔
    ∀ x j, j < n - c (σ x) → IsZero ((stalkHomology k x j).obj K) :=
  ⟨fun h => h.ge, fun h => ⟨h⟩⟩

end TStructure

end Part

end ModuleSheaf
