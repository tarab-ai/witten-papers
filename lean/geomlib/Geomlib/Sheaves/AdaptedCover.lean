/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCover
import Geomlib.Sheaves.DirectImageClass
import Geomlib.Sheaves.PerverseTStructure

/-!
# Conic covers that are adapted to perverse sheaves

Let `U` be an open subset of `Y`, let `F` be a complex on `U` whose perverse cohomology objects
`H^n(F)` have a decomposition by strict support, and let `K n` be complexes on `Y` with the
restrictions `H^n(F)` to `U`. We compare the endomorphisms of the `K n` with their values on the
stalks at the vertices of a conic covering of `Y`. For this every point of `Y` must be connected
with a vertex in a set on which the homology sheaves of all `K n` are local systems.

## Main definitions

* `ConicCover.IsAdapted 𝔘 K`: the covering `𝔘` is adapted to the complexes `K i`.

## Main results

* `ConicCover.eq_zero_of_stalk_vertex`: an endomorphism of `K n` that is zero on the stalks at the
  vertices is zero.
* `ConicCover.ι_comp_comp_π_of_stalk_vertex`: an endomorphism of the sum of the `(K n)⟦-n⟧` that is
  the identity on the stalks at the vertices is unipotent.
-/

open CategoryTheory Limits Pretriangulated Triangulated TopologicalSpace DerivedCategory

universe w w' v v' u u'

/-- A functor that is exact maps a morphism of the derived category to zero on the homology in every
degree if the derived functor maps it to zero. -/
theorem CategoryTheory.Functor.map_homologyFunctor_map_eq_zero {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w} A] {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory.{w'} B]
    (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {K L : DerivedCategory A} {φ : K ⟶ L} (n : ℤ)
    (h : (homologyFunctor B n).map (P.mapDerivedCategory.map φ) = 0) :
    P.map ((homologyFunctor A n).map φ) = 0 := by
  have h1 := (P.mapDerivedCategoryHomologyIso n).hom.naturality φ
  rw [← cancel_epi ((P.mapDerivedCategoryHomologyIso n).hom.app K), comp_zero]
  refine h1.symm.trans ?_
  rw [Functor.comp_map, h, zero_comp]

namespace ConicCover

variable {Y : TopCat.{u}} {N : Type v} [PartialOrder N] {k : Type u} [Field k]
  [∀ Z : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Z)]

/-- **The covering is adapted to the complexes `K i`**: it is conic for all of them, and every point
lies in a connected set which contains the vertex of a cone and on which all homology sheaves of the
`K i` are local systems. -/
structure IsAdapted (𝔘 : ConicCover N Y) {ι : Type*} (K : ι → DerivedCategory (ModuleSheaf k Y)) :
    Prop where
  isConicComplex (i : ι) : 𝔘.isConicComplex k (K i)
  exists_stratum (y : Y) : ∃ (Z : Set Y) (I : N), IsPreconnected Z ∧ y ∈ Z ∧
    (𝔘.cone I).vertex ∈ Z ∧
    ∀ i n, ModuleSheaf.IsLocalSystemOn Z ((homologyFunctor _ n).obj (K i))

namespace IsAdapted

variable {𝔘 : ConicCover N Y} {ι : Type*} {K : ι → DerivedCategory (ModuleSheaf k Y)}

/-- A morphism between two of the complexes that is zero on the stalks at the vertices is zero on
all stalks of the homology sheaves. -/
theorem stalk_homology_map_eq_zero (h𝔘 : 𝔘.IsAdapted K) [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
    {i j : ι} {ψ : K i ⟶ K j}
    (hψ : ∀ I, (ModuleSheaf.stalk k (𝔘.cone I).vertex).mapDerivedCategory.map ψ = 0) (y : Y)
    (n : ℤ) : (ModuleSheaf.stalk k y).map ((homologyFunctor _ n).map ψ) = 0 := by
  obtain ⟨Z, I, hZ, hy, hI, h⟩ := h𝔘.exists_stratum y
  refine (h i n).stalk_map_eq_zero hZ (h j n) hI ?_ hy
  refine Functor.map_homologyFunctor_map_eq_zero _ n ?_
  rw [hψ, Functor.map_zero]

end IsAdapted

variable {U : Opens Y} {C : Type u'} [Category.{v'} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {𝒞 : ClosedFamily (TopCat.of U)} {R : C ⥤ DerivedCategory (ModuleSheaf k (TopCat.of U))}
  [R.CommShift ℤ] [R.IsTriangulated] [R.Full] (p : PerverseTStructure 𝒞 R) {F : C}
  {K : ℤ → DerivedCategory (ModuleSheaf k Y)} {𝔘 : ConicCover N Y}

/-- **An endomorphism of the perverse cohomology is zero if it is zero on the stalks at the vertices
of an adapted conic covering.** -/
theorem eq_zero_of_stalk_vertex (h𝔘 : 𝔘.IsAdapted K)
    (hU : ∀ i j, ModuleSheaf.BijectiveOnPullback (ModuleSheaf.openIncl U) (K i) (K j))
    (hF : p.IsStrictlyDecomposable F)
    (e : ∀ n, R.obj (p.coh F n).obj ≅
      (ModuleSheaf.pullback k (ModuleSheaf.openIncl U)).mapDerivedCategory.obj (K n))
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] {n : ℤ} {ψ : K n ⟶ K n}
    (hψ : ∀ I, (ModuleSheaf.stalk k (𝔘.cone I).vertex).mapDerivedCategory.map ψ = 0) : ψ = 0 := by
  let J := ModuleSheaf.pullback k (ModuleSheaf.openIncl U)
  let P := p.coh F n
  -- the restriction to `U` is an endomorphism `f` of the perverse sheaf `H^n(F)`
  obtain ⟨f, hf⟩ := R.map_surjective ((e n).hom ≫ J.mapDerivedCategory.map ψ ≫ (e n).inv)
  let f' : P ⟶ P := ObjectProperty.homMk f
  have hstalk (x : TopCat.of U) (i : ℤ) : (ModuleSheaf.stalk k x).map
      ((homologyFunctor _ i).map (R.map (p.t.heart.ι.map f'))) = 0 := by
    have h1 : (ModuleSheaf.stalk k x).map
        ((homologyFunctor _ i).map (J.mapDerivedCategory.map ψ)) = 0 := by
      have h2 := (J.mapDerivedCategoryHomologyIso i).hom.naturality ψ
      have h3 : (ModuleSheaf.stalk k x).map (J.map ((homologyFunctor _ i).map ψ)) = 0 :=
        (ModuleSheaf.stalk_map_pullback_map_eq_zero_iff _ _ _).2
          (h𝔘.stalk_homology_map_eq_zero hψ _ i)
      rw [← cancel_mono ((ModuleSheaf.stalk k x).map
        ((J.mapDerivedCategoryHomologyIso i).hom.app (K n))), zero_comp, ← Functor.map_comp]
      refine (congrArg _ h2).trans (((ModuleSheaf.stalk k x).map_comp _ _).trans ?_)
      exact (congrArg (_ ≫ ·) h3).trans comp_zero
    have h4 : R.map (p.t.heart.ι.map f') =
      (e n).hom ≫ J.mapDerivedCategory.map ψ ≫ (e n).inv := hf
    rw [h4]
    simp only [Functor.map_comp, h1, zero_comp, comp_zero]
  -- the components of `f` for the decomposition by strict support are zero
  have hf' : f' = 0 := by
    obtain ⟨D, hD⟩ := hF n
    rw [D.eq_sum D f']
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨b, hb, h⟩ := (hD a ha).exists_eq_zero (D.hasStrictSupport a)
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 (show ¬ (a : Closeds (TopCat.of U)) ≤ b from hb.not_ge)
    rw [h x hx hx' (D.ι a ≫ f' ≫ D.π a) fun i => by
      simp only [Functor.map_comp, hstalk, zero_comp, comp_zero], zero_comp, comp_zero]
  have h1 : J.mapDerivedCategory.map ψ = 0 := by
    have h2 : f = 0 := congrArg (fun g => p.t.heart.ι.map g) hf'
    rw [h2, R.map_zero] at hf
    rw [← cancel_epi (e n).hom, ← cancel_mono (e n).inv, Category.assoc, ← hf]
    simp
  -- the restriction to `U` is injective
  have h2 : ShiftedHom.mk₀ (0 : ℤ) rfl ψ = 0 := (hU n n 0).injective <| by
    change (ShiftedHom.mk₀ (0 : ℤ) rfl ψ).map J.mapDerivedCategory =
      (0 : ShiftedHom (K n) (K n) (0 : ℤ)).map J.mapDerivedCategory
    rw [ShiftedHom.map_mk₀, h1, ShiftedHom.mk₀_zero, ShiftedHom.map_zero]
  refine (ShiftedHom.homEquiv (0 : ℤ) rfl).injective ?_
  change ShiftedHom.mk₀ (0 : ℤ) rfl ψ = ShiftedHom.mk₀ (0 : ℤ) rfl 0
  rw [h2, ShiftedHom.mk₀_zero]

private theorem shiftedHom_eq_zero_of_neg
    (hU : ∀ i j, ModuleSheaf.BijectiveOnPullback (ModuleSheaf.openIncl U) (K i) (K j))
    (e : ∀ n, R.obj (p.coh F n).obj ≅
      (ModuleSheaf.pullback k (ModuleSheaf.openIncl U)).mapDerivedCategory.obj (K n))
    {n m d : ℤ} (hd : d < 0) (β : ShiftedHom (K n) (K m) d) : β = 0 := by
  let J := (ModuleSheaf.pullback k (ModuleSheaf.openIncl U)).mapDerivedCategory
  -- on `U` this is a morphism of negative degree between perverse sheaves
  obtain ⟨g, hg⟩ := R.map_surjective ((e n).hom ≫ β.map J ≫ (e m).inv⟦d⟧' ≫
    (R.commShiftIso d).inv.app (p.coh F m).obj)
  have h1 : g = 0 := by
    have h2 := ((p.t.mem_heart_iff _).1 (p.coh F n).property).1
    have h3 := ((p.t.mem_heart_iff _).1 (p.coh F m).property).2
    have h4 := p.t.isGE_shift (p.coh F m).obj 0 d (-d)
    exact p.t.zero g 0 (-d)
  refine (hU n m d).injective ?_
  change β.map J = (0 : ShiftedHom (K n) (K m) d).map J
  rw [h1, R.map_zero] at hg
  rw [ShiftedHom.map_zero, ← cancel_epi (e n).hom, ← cancel_mono ((e m).inv⟦d⟧'),
    ← cancel_mono ((R.commShiftIso d).inv.app (p.coh F m).obj)]
  simpa using hg.symm

/-- **An endomorphism of the sum of the `K n`, each placed in degree `n`, that is the identity on
the stalks at the vertices is unipotent**: it has no component from `n` to `m > n`, and the
components from `n` to `n` are the identity. -/
theorem ι_comp_comp_π_of_stalk_vertex (h𝔘 : 𝔘.IsAdapted K)
    (hU : ∀ i j, ModuleSheaf.BijectiveOnPullback (ModuleSheaf.openIncl U) (K i) (K j))
    (hF : p.IsStrictlyDecomposable F)
    (e : ∀ n, R.obj (p.coh F n).obj ≅
      (ModuleSheaf.pullback k (ModuleSheaf.openIncl U)).mapDerivedCategory.obj (K n))
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] (S : Finset ℤ)
    (α : (⨁ fun n : S => (K n)⟦(-(n : ℤ))⟧) ⟶ ⨁ fun n : S => (K n)⟦(-(n : ℤ))⟧)
    (hα : ∀ I, (ModuleSheaf.stalk k (𝔘.cone I).vertex).mapDerivedCategory.map α = 𝟙 _) :
    (∀ n m : S, (n : ℤ) < m → biproduct.ι _ n ≫ α ≫ biproduct.π _ m = 0) ∧
      ∀ n : S, biproduct.ι _ n ≫ α ≫ biproduct.π _ n = 𝟙 _ := by
  constructor
  · intro n m hnm
    -- the component is the shift of a morphism of degree `n - m`
    let a : (K m)⟦(-(m : ℤ))⟧ ≅ ((K m)⟦((n : ℤ) - m)⟧)⟦(-(n : ℤ))⟧ :=
      (shiftFunctorAdd' _ ((n : ℤ) - m) (-(n : ℤ)) (-(m : ℤ)) (by ring)).app (K m)
    obtain ⟨β, hβ⟩ := (shiftFunctor _ (-(n : ℤ))).map_surjective
      (biproduct.ι (fun n : S => (K n)⟦(-(n : ℤ))⟧) n ≫ α ≫ biproduct.π _ m ≫ a.hom)
    rw [shiftedHom_eq_zero_of_neg p hU e (by lia) β, Functor.map_zero] at hβ
    rw [← cancel_mono a.hom, zero_comp, hβ]
    simp only [Category.assoc]
  · intro n
    obtain ⟨θ, hθ⟩ := (shiftFunctor _ (-(n : ℤ))).map_surjective
      (biproduct.ι (fun n : S => (K n)⟦(-(n : ℤ))⟧) n ≫ α ≫ biproduct.π _ n - 𝟙 _)
    have h1 : θ = 0 := by
      refine eq_zero_of_stalk_vertex p h𝔘 hU hF e fun I => ?_
      let P := (ModuleSheaf.stalk k (𝔘.cone I).vertex).mapDerivedCategory
      have h2 : P.map (θ⟦(-(n : ℤ))⟧') = 0 := by
        rw [hθ, P.map_sub, P.map_comp, P.map_comp, hα I]
        change P.map _ ≫ 𝟙 _ ≫ P.map _ - _ = 0
        rw [Category.id_comp, ← P.map_comp, biproduct.ι_π_self, sub_self]
      have h3 : (P.map θ)⟦(-(n : ℤ))⟧' = 0 := by
        rw [← cancel_epi ((P.commShiftIso (-(n : ℤ))).hom.app (K n)), comp_zero,
          ← P.commShiftIso_hom_naturality, h2, zero_comp]
      exact (shiftFunctor _ (-(n : ℤ))).map_injective (h3.trans (Functor.map_zero _ _ _).symm)
    rw [h1, Functor.map_zero] at hθ
    exact sub_eq_zero.1 hθ.symm

end ConicCover
