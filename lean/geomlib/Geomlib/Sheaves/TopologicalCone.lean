/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ClosedRestriction
import Mathlib.Topology.UnitInterval

/-!
# Cones in a topological space, and sheaves that are constant along the rays

A cone in the space `X` is a closed subset `A` with a point `p`, the vertex, a subset `B`, the base,
and coordinates `ρ : B × (0, 1] → A \ {p}`, such that the sets `{p} ∪ ρ(B × (0, ε))` form a basis of
the neighborhoods of `p` in `A`. For compact `B` this is the topology of the quotient of
`B × [0, 1]` by `B × {0}`; for other `B` it can be coarser. A sheaf `F` on `X` is conic for `A` if
it is constant along the rays `{b} × (0, 1]`: on `A \ {p}` it is the inverse image of a sheaf
on `B`.

## Main definitions

* `TopologicalCone X`: a cone in `X`.
* `TopologicalCone.ofIsCompact`: a cone given by compact sets `A` and `B` in a Hausdorff space.
* `TopologicalCone.ofContinuous`: a cone given by a continuous map on `B × [0, 1]`, for a compact
  set `B` in a Hausdorff space.
* `TopologicalCone.IsUnionOfRays`: the subsets that contain with a point of `A \ {p}` its ray.
* `TopologicalCone.isConic`: the sheaves that are conic for the cone.
* `TopologicalCone.conicOn`, `TopologicalCone.conicOnRays`: the conic sheaves that are zero outside
  `A`, and outside `A \ {p}`.

## Main results

* `TopologicalCone.mem_nhdsWithin_vertex_iff`: the neighborhoods of the vertex in `A`.
* `TopologicalCone.isConic_iff_base`: a sheaf `F` is conic if and only if it is on `A \ {p}` the
  inverse image of its restriction to `B`.
* `TopologicalCone.isConic_const`: a constant sheaf is conic.
* `TopologicalCone.isConic_restrictClosed`, `TopologicalCone.isConic_restrictDiff`: let `F` be
  conic, and let `Z` and `Z'` be closed unions of rays. Then the restriction `F^Z` of `F` to `Z` and
  the part of `F` on `Z \ Z'`, extended by zero, are conic.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology

universe u

/-! ### Cones -/

/-- A closed subset `A` of the space `X` with the structure of a cone: a vertex `p`, a base `B ⊆ A`
and coordinates `ρ : B × (0, 1] → X` on `A \ {p}` with `ρ(b, 1) = b`. The point `ρ(b, t)` tends to
`p` for `t → 0`, uniformly in `b`. The base may be empty; then `A = {p}`. The space `X` need not be
a Hausdorff space, and `B` need not be compact. -/
structure TopologicalCone (X : TopCat.{u}) where
  /-- The closed set `A`. -/
  carrier : Closeds X
  /-- The vertex `p`. -/
  vertex : X
  /-- The base `B`. -/
  base : Set X
  /-- The coordinates `ρ`. The set `ρ({b} × (0, 1])` is the ray through `b`. -/
  ray : base × Set.Ioc (0 : ℝ) 1 → X
  vertex_mem : vertex ∈ carrier
  isClosed_vertex : IsClosed {vertex}
  isEmbedding_ray : IsEmbedding ray
  range_ray : Set.range ray = (carrier : Set X) \ {vertex}
  ray_one : ∀ b, ray (b, ⟨1, Set.right_mem_Ioc.2 one_pos⟩) = b
  /-- Condition (i): the points `ρ(b, t)` with small `t` are near the vertex. -/
  exists_ray_mem : ∀ N ∈ 𝓝 vertex, ∃ ε > (0 : ℝ), ∀ x, (x.2 : ℝ) ≤ ε → ray x ∈ N
  /-- Condition (ii): the points with `t ≥ ε` form a closed set. For `ε = 1` it says that the base
  is closed. Together with (i) it determines the neighborhoods of the vertex in `A`, see
  `TopologicalCone.mem_nhdsWithin_vertex_iff`. -/
  isClosed_image_ray : ∀ ε > (0 : ℝ), IsClosed (ray '' {x | ε ≤ x.2})

namespace TopologicalCone

section Basic

variable {X : TopCat.{u}} (A : TopologicalCone X)

/-- The space `O = B × (0, 1]`. -/
abbrev raySpace : TopCat.{u} := TopCat.of (A.base × Set.Ioc (0 : ℝ) 1)

/-- The coordinates `ρ : B × (0, 1] ⟶ X`. -/
def rayHom : A.raySpace ⟶ X := TopCat.ofHom ⟨A.ray, A.isEmbedding_ray.continuous⟩

/-- The projection `q : B × (0, 1] ⟶ B`. -/
def rayProj : A.raySpace ⟶ TopCat.of A.base := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

theorem ray_mem (x : A.base × Set.Ioc (0 : ℝ) 1) : A.ray x ∈ (A.carrier : Set X) \ {A.vertex} :=
  A.range_ray ▸ Set.mem_range_self x

theorem base_subset : A.base ⊆ A.carrier := fun b hb => by
  have h := (A.ray_mem (⟨b, hb⟩, ⟨1, Set.right_mem_Ioc.2 one_pos⟩)).1
  rwa [A.ray_one] at h

theorem isClosed_base : IsClosed A.base := by
  have h : A.ray '' {x | (1 : ℝ) ≤ x.2} = A.base := by
    ext x
    constructor
    · rintro ⟨⟨b, t⟩, ht, rfl⟩
      have h1 : t = ⟨1, Set.right_mem_Ioc.2 one_pos⟩ := Subtype.ext (le_antisymm t.2.2 ht)
      rw [h1, A.ray_one]
      exact b.2
    · exact fun hx => ⟨(⟨x, hx⟩, ⟨1, Set.right_mem_Ioc.2 one_pos⟩), le_refl (1 : ℝ), A.ray_one _⟩
  exact h ▸ A.isClosed_image_ray 1 one_pos

/-- **The neighborhoods of the vertex in the cone** are the sets that contain the vertex and all
points `ρ(b, t)` with `t ≤ ε`, for some `ε > 0` that does not depend on `b`. -/
theorem mem_nhdsWithin_vertex_iff (U : Set X) : U ∈ 𝓝[(A.carrier : Set X)] A.vertex ↔
    A.vertex ∈ U ∧ ∃ ε > (0 : ℝ), ∀ x, (x.2 : ℝ) ≤ ε → A.ray x ∈ U := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  constructor
  · rintro ⟨W, hW, h⟩
    obtain ⟨ε, hε, h1⟩ := A.exists_ray_mem W hW
    exact ⟨h ⟨mem_of_mem_nhds hW, A.vertex_mem⟩, ε, hε, fun x hx => h ⟨h1 x hx, (A.ray_mem x).1⟩⟩
  · rintro ⟨hp, ε, hε, h⟩
    refine ⟨(A.ray '' {x | ε ≤ x.2})ᶜ, (A.isClosed_image_ray ε hε).isOpen_compl.mem_nhds
      fun ⟨x, _, hx⟩ => (A.ray_mem x).2 hx, ?_⟩
    rintro y ⟨hy, hyA⟩
    by_cases hyp : y = A.vertex
    · exact hyp ▸ hp
    · obtain ⟨x, rfl⟩ := A.range_ray.ge ⟨hyA, hyp⟩
      exact h x (le_of_not_ge fun h' => hy ⟨x, h', rfl⟩)

/-- **Compact cones.** The conditions (i) and (ii) hold automatically if `X` is a Hausdorff space
and `A` and `B` are compact. -/
def ofIsCompact [T2Space X] (carrier : Set X) (vertex : X) (base : Set X)
    (ray : base × Set.Ioc (0 : ℝ) 1 → X) (hA : IsCompact carrier) (hB : IsCompact base)
    (vertex_mem : vertex ∈ carrier) (isEmbedding_ray : IsEmbedding ray)
    (range_ray : Set.range ray = carrier \ {vertex})
    (ray_one : ∀ b, ray (b, ⟨1, Set.right_mem_Ioc.2 one_pos⟩) = b) : TopologicalCone X where
  carrier := ⟨carrier, hA.isClosed⟩
  vertex := vertex
  base := base
  ray := ray
  vertex_mem := vertex_mem
  isClosed_vertex := isClosed_singleton
  isEmbedding_ray := isEmbedding_ray
  range_ray := range_ray
  ray_one := ray_one
  exists_ray_mem N hN := by
    obtain ⟨U, hUN, hU, hp⟩ := mem_nhds_iff.1 hN
    -- the coordinates of the points outside `U` form a compact set, on which `t` has a minimum
    have h1 : IsCompact (ray ⁻¹' Uᶜ) := by
      rw [isEmbedding_ray.isCompact_iff, Set.image_preimage_eq_inter_range, range_ray]
      convert hA.diff hU using 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun h' => h.2 (h' ▸ hp)⟩⟩
    obtain h2 | h2 := (ray ⁻¹' Uᶜ).eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun x _ => hUN (not_not.1 fun hx => h2.le (show x ∈ ray ⁻¹' Uᶜ from hx))⟩
    · obtain ⟨y, -, hy⟩ := h1.exists_isMinOn h2
        (f := fun x : base × Set.Ioc (0 : ℝ) 1 => (x.2 : ℝ)) (by fun_prop)
      refine ⟨y.2 / 2, half_pos y.2.2.1, fun x hx => hUN (not_not.1 fun hx' => ?_)⟩
      exact absurd ((isMinOn_iff.1 hy x hx').trans hx) (not_le.2 (half_lt_self y.2.2.1))
  isClosed_image_ray ε hε := by
    have : CompactSpace base := isCompact_iff_compactSpace.1 hB
    have h1 : IsCompact {t : Set.Ioc (0 : ℝ) 1 | ε ≤ t} := by
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      convert isCompact_Icc (a := ε) (b := (1 : ℝ)) using 1
      ext t
      exact ⟨fun ⟨s, hs, h⟩ => h ▸ ⟨hs, s.2.2⟩, fun h => ⟨⟨t, hε.trans_le h.1, h.2⟩, h.1, rfl⟩⟩
    have h2 : {x : base × Set.Ioc (0 : ℝ) 1 | ε ≤ x.2} =
        Set.univ ×ˢ {t : Set.Ioc (0 : ℝ) 1 | ε ≤ t} := by
      ext x
      simp
    rw [h2]
    exact ((isCompact_univ.prod h1).image isEmbedding_ray.continuous).isClosed

/-- **Compact cones from maps on `B × [0, 1]`.** Let `X` be a Hausdorff space, `B ⊆ X` a compact
subset and `p` a point. A continuous map `f : B × [0, 1] → X` with `f (b, 0) = p` and `f (b, 1) = b`
that is injective for `t ≠ 0` and has the value `p` only for `t = 0` gives a cone with the vertex
`p` and the base `B`. Its underlying set consists of `p` and the image of `f`. -/
def ofContinuous [T2Space X] (vertex : X) (base : Set X) (hB : IsCompact base)
    (f : base × unitInterval → X) (hf : Continuous f) (f_zero : ∀ b, f (b, 0) = vertex)
    (f_one : ∀ b, f (b, 1) = b) (hinj : ∀ x y, x.2 ≠ 0 → y.2 ≠ 0 → f x = f y → x = y)
    (hne : ∀ x, x.2 ≠ 0 → f x ≠ vertex) : TopologicalCone X :=
  have : CompactSpace base := isCompact_iff_compactSpace.1 hB
  have h0 (x : base × Set.Ioc (0 : ℝ) 1) :
      (⟨x.2, x.2.2.1.le, x.2.2.2⟩ : unitInterval) ≠ 0 := fun h =>
    x.2.2.1.ne' (congrArg Subtype.val h)
  ofIsCompact (insert vertex (Set.range f)) vertex base
    (fun x => f (x.1, ⟨x.2, x.2.2.1.le, x.2.2.2⟩)) ((isCompact_range hf).insert _) hB
    (Set.mem_insert _ _)
    (by
      let i (x : base × Set.Ioc (0 : ℝ) 1) : base × unitInterval :=
        (x.1, ⟨x.2, x.2.2.1.le, x.2.2.2⟩)
      let g (x : base × Set.Ioc (0 : ℝ) 1) : {x : X // x ≠ vertex} := ⟨f (i x), hne _ (h0 x)⟩
      have hi : IsEmbedding i := IsEmbedding.id.prodMap
        (IsEmbedding.inclusion Set.Ioc_subset_Icc_self)
      have hg : IsClosedEmbedding g := by
        refine .of_continuous_injective_isClosedMap ((hf.comp hi.continuous).subtype_mk _)
          (fun x y h => hi.injective (hinj _ _ (h0 x) (h0 y) (congrArg Subtype.val h))) ?_
        intro C hC
        obtain ⟨D, hD, rfl⟩ := hi.isClosed_iff.1 hC
        convert (hf.isClosedMap D hD).preimage continuous_subtypeVal using 1
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨i x, hx, rfl⟩
        · rintro ⟨⟨b, t⟩, hx, hy⟩
          have ht : t ≠ 0 := by
            rintro rfl
            exact y.2 (hy.symm.trans (f_zero b))
          exact ⟨(b, ⟨t, unitInterval.pos_iff_ne_zero.2 ht, t.2.2⟩), hx, Subtype.ext hy⟩
      exact IsEmbedding.subtypeVal.comp hg.isEmbedding)
    (by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨.inr ⟨_, rfl⟩, hne _ (h0 x)⟩
      · rintro ⟨rfl | ⟨⟨b, t⟩, rfl⟩, hy⟩
        · exact (hy rfl).elim
        · have ht : t ≠ 0 := by
            rintro rfl
            exact hy (f_zero b)
          exact ⟨(b, ⟨t, unitInterval.pos_iff_ne_zero.2 ht, t.2.2⟩), rfl⟩)
    f_one

/-- The subset `Z` contains with a point of `A \ {p}` the whole ray through this point. Nothing is
said about the vertex and the points outside `A`. -/
def IsUnionOfRays (Z : Set X) : Prop := ∀ b t t', A.ray (b, t) ∈ Z → A.ray (b, t') ∈ Z

variable {A}

theorem isUnionOfRays_of_subset {Z : Set X} (h : (A.carrier : Set X) \ {A.vertex} ⊆ Z) :
    A.IsUnionOfRays Z := fun _ _ _ _ => h (A.ray_mem _)

/-- A closed union of rays that contains a point of `A \ {p}` contains the vertex. -/
theorem IsUnionOfRays.vertex_mem {Z : Set X} (h : A.IsUnionOfRays Z) (hZ : IsClosed Z) {x : X}
    (hx : x ∈ (A.carrier : Set X) \ {A.vertex}) (hxZ : x ∈ Z) : A.vertex ∈ Z := by
  rw [← A.range_ray] at hx
  obtain ⟨⟨b, t⟩, rfl⟩ := hx
  by_contra hp
  obtain ⟨ε, hε, h1⟩ := A.exists_ray_mem Zᶜ (hZ.isOpen_compl.mem_nhds hp)
  exact h1 (b, ⟨min ε 1, lt_min hε one_pos, min_le_right _ _⟩) (min_le_left _ _) (h b t _ hxZ)

end Basic

end TopologicalCone

/-! ### The inverse image of the part of a sheaf on a difference -/

namespace ModuleSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}

/-- The part of `F` on `Z \ Z'` has the stalks of `F` at the points of `Z \ Z'`. -/
theorem nonempty_stalk_restrictDiff_iso {Z Z' : Closeds X} (h : Z' ≤ Z) (F : ModuleSheaf k X)
    {x : X} (hx : x ∈ Z) (hx' : x ∉ Z') :
    Nonempty ((stalk k x).obj ((restrictDiff k h).obj F) ≅ (stalk k x).obj F) := by
  have h1 := isIso_stalk_restrictDiffι h F hx'
  have h2 := isIso_stalk_toRestrictClosed Z F hx
  exact ⟨asIso ((stalk k x).map ((restrictDiffι k h).app F)) ≪≫
    (asIso ((stalk k x).map ((toRestrictClosed k Z).app F))).symm⟩

/-- The inverse image of the part of `F` on `Z \ Z'` is the part of `f⁻¹ F` on `f⁻¹ Z \ f⁻¹ Z'`. -/
theorem nonempty_pullback_restrictDiff_iso (f : X ⟶ Y) {Z Z' : Closeds Y} (h : Z' ≤ Z)
    {W W' : Closeds X} (h' : W' ≤ W) (hW : (W : Set X) = f ⁻¹' Z) (hW' : (W' : Set X) = f ⁻¹' Z')
    (F : ModuleSheaf k Y) : Nonempty ((pullback k f).obj ((restrictDiff k h).obj F) ≅
      (restrictDiff k h').obj ((pullback k f).obj F)) := by
  obtain rfl : W = Z.preimage f.hom.continuous := Closeds.ext hW
  obtain rfl : W' = Z'.preimage f.hom.continuous := Closeds.ext hW'
  obtain ⟨e, he⟩ := exists_pullback_restrictClosed_iso f Z F
  obtain ⟨e', he'⟩ := exists_pullback_restrictClosed_iso f Z' F
  have h1 : (pullback k f).map ((restrictClosedMap k h).app F) ≫ e'.hom =
      e.hom ≫ (restrictClosedMap k h').app ((pullback k f).obj F) := by
    rw [← cancel_epi ((pullback k f).map ((toRestrictClosed k Z).app F)), ← Category.assoc,
      ← Functor.map_comp, toRestrictClosed_restrictClosedMap, he', ← Category.assoc, he]
    exact (toRestrictClosed_restrictClosedMap h' ((pullback k f).obj F)).symm
  exact ⟨PreservesKernel.iso (pullback k f) ((restrictClosedMap k h).app F) ≪≫
    kernel.mapIso _ _ e e' h1⟩

end ModuleSheaf

/-! ### Conic sheaves -/

namespace TopologicalCone

section Conic

open ModuleSheaf

variable (k : Type u) [Ring k] {X : TopCat.{u}} (A : TopologicalCone X)

/-- A sheaf `F` on `X` is conic for the cone `A` if it is constant along the rays: `ρ⁻¹ F` is the
inverse image of a sheaf on the base. Nothing is said about the points outside `A \ {p}`. -/
def isConic : ObjectProperty (ModuleSheaf k X) := fun F =>
  ∃ G : ModuleSheaf k (TopCat.of A.base),
    Nonempty ((ModuleSheaf.pullback k A.rayHom).obj F ≅ (ModuleSheaf.pullback k A.rayProj).obj G)

/-- The conic sheaves that are zero outside `A`. -/
def conicOn : ObjectProperty (ModuleSheaf k X) :=
  A.isConic k ⊓ ModuleSheaf.supportedOn k (A.carrier : Set X)

/-- The conic sheaves that are zero outside `A` and at the vertex. -/
def conicOnRays : ObjectProperty (ModuleSheaf k X) :=
  A.isConic k ⊓ ModuleSheaf.supportedOn k ((A.carrier : Set X) \ {A.vertex})

variable {k A}

/-- Being conic depends only on the restriction to `A \ {p}`. -/
theorem isConic_iff_of_isIso {F G : ModuleSheaf k X} (φ : F ⟶ G)
    [IsIso ((ModuleSheaf.pullback k A.rayHom).map φ)] : A.isConic k F ↔ A.isConic k G :=
  exists_congr fun _ =>
    ⟨fun ⟨e⟩ => ⟨(asIso ((ModuleSheaf.pullback k A.rayHom).map φ)).symm ≪≫ e⟩,
      fun ⟨e⟩ => ⟨asIso ((ModuleSheaf.pullback k A.rayHom).map φ) ≪≫ e⟩⟩

instance : (A.isConic k).IsClosedUnderIsomorphisms where
  of_iso e hF := (isConic_iff_of_isIso e.hom).1 hF

/-- The stalks of a conic sheaf at two points of a ray are isomorphic. -/
theorem nonempty_stalk_iso_of_isConic {F : ModuleSheaf k X} (hF : A.isConic k F) (b : A.base)
    (t t' : Set.Ioc (0 : ℝ) 1) :
    Nonempty ((stalk k (A.ray (b, t))).obj F ≅ (stalk k (A.ray (b, t'))).obj F) := by
  obtain ⟨G, ⟨e⟩⟩ := hF
  have h (t : Set.Ioc (0 : ℝ) 1) :
      Nonempty ((stalk k (A.ray (b, t))).obj F ≅ (stalk k (X := TopCat.of A.base) b).obj G) :=
    let x : A.raySpace := (b, t)
    ⟨((pullbackStalkIso k A.rayHom x).app F).symm ≪≫ (stalk k x).mapIso e ≪≫
      (pullbackStalkIso k A.rayProj x).app G⟩
  exact ⟨(h t).some ≪≫ (h t').some.symm⟩

variable (A) in
/-- A constant sheaf is conic. -/
theorem isConic_const (V : ModuleCat.{u} k) : A.isConic k ((const k X).obj V) :=
  ⟨(const k _).obj V, ⟨(constPullbackIso k A.rayHom).app V ≪≫
    ((constPullbackIso k A.rayProj).app V).symm⟩⟩

/-- If the base is empty, every sheaf is conic. -/
theorem isConic_of_isEmpty [IsEmpty A.base] (F : ModuleSheaf k X) : A.isConic k F := by
  have h : IsIso (0 : (ModuleSheaf.pullback k A.rayHom).obj F ⟶
      (ModuleSheaf.pullback k A.rayProj).obj ((const k _).obj (.of k PUnit))) :=
    (isIso_iff_stalk _).2 fun x => (IsEmpty.false x.1).elim
  exact ⟨_, ⟨@asIso _ _ _ _ _ h⟩⟩

/-- The sheaf on the base in the definition of a conic sheaf `F` can be taken as the restriction of
`F` to the base. -/
theorem isConic_iff_base (F : ModuleSheaf k X) : A.isConic k F ↔
    Nonempty ((ModuleSheaf.pullback k A.rayHom).obj F ≅ (ModuleSheaf.pullback k A.rayProj).obj
      ((ModuleSheaf.pullback k (Y := X) (X := TopCat.of A.base)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).obj F)) := by
  refine ⟨fun ⟨G, ⟨e⟩⟩ => ?_, fun h => ⟨_, h⟩⟩
  -- the section `b ↦ (b, 1)` of the projection
  let i : TopCat.of A.base ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  let j : TopCat.of A.base ⟶ A.raySpace :=
    TopCat.ofHom ⟨fun b => (b, ⟨1, Set.right_mem_Ioc.2 one_pos⟩), by fun_prop⟩
  have h1 : j ≫ A.rayHom = i := by
    ext b
    exact A.ray_one b
  have h2 : j ≫ A.rayProj = 𝟙 _ := rfl
  let e₁ : (ModuleSheaf.pullback k i).obj F ≅
      (ModuleSheaf.pullback k j).obj ((ModuleSheaf.pullback k A.rayHom).obj F) :=
    eqToIso (by rw [h1]) ≪≫ (pullbackComp k j A.rayHom).app F
  let e₂ : (ModuleSheaf.pullback k j).obj ((ModuleSheaf.pullback k A.rayProj).obj G) ≅ G :=
    ((pullbackComp k j A.rayProj).app G).symm ≪≫ eqToIso (by rw [h2]) ≪≫ (pullbackId k _).app G
  exact ⟨e ≪≫ (ModuleSheaf.pullback k A.rayProj).mapIso
    (e₁ ≪≫ (ModuleSheaf.pullback k j).mapIso e ≪≫ e₂).symm⟩

/-- The trace on the base of a closed union of rays. -/
private def trace (Z : Closeds X) : Closeds (TopCat.of A.base) :=
  ⟨Subtype.val ⁻¹' Z, Z.isClosed.preimage continuous_subtypeVal⟩

private theorem preimage_trace {Z : Closeds X} (hZ : A.IsUnionOfRays Z) :
    A.rayHom ⁻¹' Z = A.rayProj ⁻¹' (trace (A := A) Z : Set (TopCat.of A.base)) := by
  ext ⟨b, t⟩
  change A.ray (b, t) ∈ Z ↔ (b : X) ∈ Z
  rw [← A.ray_one b]
  exact ⟨hZ b t _, hZ b _ t⟩

/-- **The part of a conic sheaf** `F` on the difference `Z \ Z'` of two closed unions of rays,
extended by zero, is conic. -/
theorem isConic_restrictDiff {F : ModuleSheaf k X} (hF : A.isConic k F) {Z Z' : Closeds X}
    (h : Z' ≤ Z) (hZ : A.IsUnionOfRays Z) (hZ' : A.IsUnionOfRays Z') :
    A.isConic k ((restrictDiff k h).obj F) := by
  obtain ⟨G, ⟨e⟩⟩ := hF
  let W : Closeds A.raySpace := Z.preimage A.rayHom.hom.continuous
  let W' : Closeds A.raySpace := Z'.preimage A.rayHom.hom.continuous
  have hW : W' ≤ W := fun _ hx => h hx
  obtain ⟨e₁⟩ := nonempty_pullback_restrictDiff_iso A.rayHom h hW rfl rfl F
  obtain ⟨e₂⟩ := nonempty_pullback_restrictDiff_iso A.rayProj (Z := trace (A := A) Z)
    (Z' := trace (A := A) Z') (fun _ hx => h hx) hW (preimage_trace hZ) (preimage_trace hZ') G
  exact ⟨_, ⟨e₁ ≪≫ (restrictDiff k hW).mapIso e ≪≫ e₂.symm⟩⟩

/-- The restriction of a conic sheaf to a closed union of rays, extended by zero, is conic. -/
theorem isConic_restrictClosed {F : ModuleSheaf k X} (hF : A.isConic k F) {Z : Closeds X}
    (hZ : A.IsUnionOfRays Z) : A.isConic k ((restrictClosed k Z).obj F) := by
  obtain ⟨G, ⟨e⟩⟩ := hF
  obtain ⟨e₁, -⟩ := exists_pullback_restrictClosed_iso A.rayHom Z F
  obtain ⟨e₂, -⟩ := exists_pullback_restrictClosed_iso A.rayProj (trace (A := A) Z) G
  have h : (trace (A := A) Z).preimage A.rayProj.hom.continuous =
      Z.preimage A.rayHom.hom.continuous := Closeds.ext (preimage_trace hZ).symm
  rw [h] at e₂
  exact ⟨_, ⟨e₁ ≪≫ (restrictClosed k _).mapIso e ≪≫ e₂.symm⟩⟩

/-- The restriction of a conic sheaf to the cone, extended by zero. -/
theorem conicOn_restrictClosed {F : ModuleSheaf k X} (hF : A.isConic k F) :
    A.conicOn k ((restrictClosed k A.carrier).obj F) :=
  ⟨isConic_restrictClosed hF (isUnionOfRays_of_subset Set.sdiff_subset),
    supportedOn_restrictClosed _ F⟩

/-- The part of a conic sheaf on `A \ L`, for a closed union of rays `L ⊆ A`. -/
theorem conicOn_restrictDiff {F : ModuleSheaf k X} (hF : A.isConic k F) {L : Closeds X}
    (h : L ≤ A.carrier) (hL : A.IsUnionOfRays L) : A.conicOn k ((restrictDiff k h).obj F) :=
  ⟨isConic_restrictDiff hF h (isUnionOfRays_of_subset Set.sdiff_subset) hL,
    supportedOn_mono Set.sdiff_subset _ (supportedOn_restrictDiff h F)⟩

theorem conicOnRays_iff {F : ModuleSheaf k X} :
    A.conicOnRays k F ↔ A.conicOn k F ∧ IsZero ((stalk k A.vertex).obj F) := by
  refine ⟨fun h => ⟨⟨h.1, supportedOn_mono Set.sdiff_subset _ h.2⟩, h.2 _ fun h' => h'.2 rfl⟩,
    fun h => ⟨h.1.1, fun x hx => ?_⟩⟩
  by_cases hx' : x = A.vertex
  · exact hx' ▸ h.2
  · exact h.1.2 x fun h' => hx ⟨h', hx'⟩

end Conic

end TopologicalCone
