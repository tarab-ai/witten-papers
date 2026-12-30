/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.HomotopyInvariance
import Geomlib.Sheaves.TopologicalCone
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Extensions of conic sheaves on a cone

Let `A` be a cone in the space `X` with the vertex `p` and the base `B`. The conic sheaves of
modules are the sheaves that are constant along the rays of `A`. The computations rest on two
homotopies. On `B × (0, 1]` the coordinate `t` can be moved to `1`; so the extensions of sheaves
that come from the base are the extensions on the base. The cone can be contracted into every
neighbourhood of `p`; so a class with coefficients in a conic sheaf is zero if it is zero near `p`.

There is no hypothesis on the ring, on the space `X` or on the base; the base need not be compact.

## Main results

* `TopologicalCone.bijective_extPullback_rayProj`: the inverse image under `B × (0, 1] ⟶ B` does not
  change the extensions.
* `TopologicalCone.isConic_kernel`, `TopologicalCone.isConic_cokernel`: kernels and cokernels of
  morphisms of conic sheaves are conic.
* `TopologicalCone.ext_const_eq_zero`: `Extⁿ(V, C) = 0` for a constant sheaf `V` and a conic sheaf
  `C` that is zero outside `A \ {p}`.
* `TopologicalCone.bijective_ext_const_stalk`: `Extⁿ(V, F) = Extⁿ(V, F_p)` for a conic sheaf `F`
  that is zero outside `A`.
* `TopologicalCone.ext_const_eq_zero_of_projective`, `TopologicalCone.bijective_germ_vertex`: such a
  sheaf has no cohomology in positive degrees, and its global sections are the germs at `p`.
* `TopologicalCone.ext_eq_zero_of_supportedOn_compl_base`: `Extⁿ(C, F_{A \ B}) = 0` for `C` and `F`
  as above, where `F_{A \ B}` is the part of `F` outside the base.
* `ModuleSheaf.bijective_mapExtAddHom_stalk`: `Extⁿ(F, G) = Extⁿ(F_x, G_x)` if `G` is zero outside
  the closed point `x`.
* `ModuleSheaf.bijective_apply_germ_freeSection`: the stalk of the free sheaf `P_V` at a point of
  `V` is free with one generator.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian

universe u

/-! ### Sheaves that are zero outside an open subset or a closed point -/

namespace ModuleSheaf

variable {k : Type u} [Ring k] {X : TopCat.{u}}

/-- Two sheaves that are zero outside an open subset are isomorphic if their restrictions are. -/
theorem nonempty_iso_of_isOpenEmbedding {O : TopCat.{u}} {j : O ⟶ X}
    (hj : IsOpenEmbedding j) {F G : ModuleSheaf k X} (hF : supportedOn k (Set.range j) F)
    (hG : supportedOn k (Set.range j) G) (e : (pullback k j).obj F ≅ (pullback k j).obj G) :
    Nonempty (F ≅ G) := by
  have := isIso_extendZeroAdj_counit_app hj hF
  have := isIso_extendZeroAdj_counit_app hj hG
  exact ⟨(asIso ((extendZeroAdj k hj).counit.app F)).symm ≪≫ (extendZero k hj).mapIso e ≪≫
    asIso ((extendZeroAdj k hj).counit.app G)⟩

section Skyscraper

variable {x : X} [∀ U : Opens X, Decidable (x ∈ U)]

private theorem isIso_skyscraper_counit_app (V : ModuleCat.{u} k) :
    IsIso ((stalkSkyscraperSheafAdjunction x).counit.app V) :=
  (skyscraperPresheafStalkOfSpecializes x V specializes_rfl).isIso_hom

private theorem isZero_stalk_skyscraper (hx : IsClosed ({x} : Set X)) {y : X} (hy : y ≠ x)
    (V : ModuleCat.{u} k) : IsZero ((stalk k y).obj ((skyscraperSheafFunctor x).obj V)) :=
  (skyscraperPresheafStalkOfNotSpecializesIsTerminal x V fun h => hy (h.mem_closed hx rfl)).isZero

variable (k x) in
private theorem preservesFiniteLimits_skyscraper :
    PreservesFiniteLimits (skyscraperSheafFunctor x : ModuleCat.{u} k ⥤ ModuleSheaf k X) := by
  have : PreservesLimitsOfSize.{u, u} (skyscraperSheafFunctor x : _ ⥤ ModuleSheaf k X) :=
    (stalkSkyscraperSheafAdjunction x).rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize.preservesFiniteLimits _

/-- The skyscraper sheaf at a closed point is an exact functor of the module. -/
private theorem preservesFiniteColimits_skyscraper (hx : IsClosed ({x} : Set X)) :
    PreservesFiniteColimits (skyscraperSheafFunctor x : ModuleCat.{u} k ⥤ ModuleSheaf k X) := by
  let Φ := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x
  have := preservesFiniteLimits_skyscraper k x
  have : (skyscraperSheafFunctor x : _ ⥤ ModuleSheaf k X).Additive := Φ.right_adjoint_additive
  have : (skyscraperSheafFunctor x : _ ⥤ ModuleSheaf k X).PreservesEpimorphisms :=
    ⟨fun {V W} f _ => by
      rw [epi_iff_stalk]
      intro y
      by_cases hy : y = x
      · subst hy
        have hV : IsIso (Φ.counit.app V) := isIso_skyscraper_counit_app V
        have hW : IsIso (Φ.counit.app W) := isIso_skyscraper_counit_app W
        have h1 : (stalk k y).map ((skyscraperSheafFunctor y).map f) =
            Φ.counit.app V ≫ f ≫ inv (Φ.counit.app W) := by
          rw [← Category.assoc, IsIso.eq_comp_inv]
          exact Φ.counit.naturality f
        rw [h1]
        infer_instance
      · exact ⟨fun _ _ _ => (isZero_stalk_skyscraper hx hy W).eq_of_src _ _⟩⟩
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS => ?_
  have := hS.epi_g
  exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1
    inferInstance S hS).1, inferInstance⟩

private theorem isIso_skyscraper_unit_app (hx : IsClosed ({x} : Set X)) {G : ModuleSheaf k X}
    (hG : supportedOn k {x} G) : IsIso ((stalkSkyscraperSheafAdjunction x).unit.app G) := by
  let Φ := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x
  rw [isIso_iff_stalk]
  intro y
  by_cases hy : y = x
  · subst hy
    have h1 : (stalk k y).map (Φ.unit.app G) ≫ Φ.counit.app ((stalk k y).obj G) = 𝟙 _ :=
      Φ.left_triangle_components G
    have hG : IsIso (Φ.counit.app ((stalk k y).obj G)) := isIso_skyscraper_counit_app _
    have : IsIso ((stalk k y).map (Φ.unit.app G) ≫ Φ.counit.app ((stalk k y).obj G)) := by
      rw [h1]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ (Φ.counit.app ((stalk k y).obj G))
  · exact (hG y hy).isIso (isZero_stalk_skyscraper hx hy _) _

end Skyscraper

/-- **Extensions and closed points**: if the sheaf `G` is zero outside the closed point `x`, then
`Extⁿ(F, G)` is the group of the extensions of the stalks at `x`. -/
theorem bijective_mapExtAddHom_stalk {x : X} (hx : IsClosed ({x} : Set X)) (F : ModuleSheaf k X)
    {G : ModuleSheaf k X} (hG : supportedOn k {x} G) (n : ℕ) :
    Function.Bijective ((stalk k x).mapExtAddHom F G n : Ext.{u} F G n → Ext.{u} _ _ n) := by
  classical
  let Φ := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x
  have := preservesFiniteColimits_skyscraper (k := k) hx
  have := preservesFiniteLimits_skyscraper k x
  have : (skyscraperSheafFunctor x : _ ⥤ ModuleSheaf k X).Additive := Φ.right_adjoint_additive
  have : IsIso (Φ.unit.app G) := isIso_skyscraper_unit_app hx hG
  let e := Φ.extEquiv (X := F) (Y := (stalk k x).obj G) (n := n)
  have h (a : Ext.{u} F G n) : e ((stalk k x).mapExtAddHom F G n a) =
      a.comp (Ext.mk₀ (Φ.unit.app G)) (add_zero n) := by
    have h1 := Ext.mapExactFunctor_comp_mk₀_natTransApp a Φ.unit
    rw [Ext.id_mapExactFunctor, Ext.comp_mapExactFunctor] at h1
    exact (Φ.extEquiv_apply _).trans h1.symm
  rw [← Function.Bijective.of_comp_iff' e.bijective]
  have h2 : e ∘ ((stalk k x).mapExtAddHom F G n : Ext.{u} F G n → _) =
      Ext.congrIso (Iso.refl F) (asIso (Φ.unit.app G)) := by
    funext a
    exact (h a).trans (by simp [Ext.congrIso_apply])
  rw [h2]
  exact AddEquiv.bijective _

/-- The stalk of `P_V` at a point `x` of `V` is free with one generator, the germ of the canonical
section: a linear map on it is determined by its value there, and every value occurs. -/
theorem bijective_apply_germ_freeSection {V : Opens X} {x : X} (hx : x ∈ V) (M : ModuleCat.{u} k) :
    Function.Bijective fun ψ : (stalk k x).obj ((free k X).obj V) ⟶ M =>
      ψ (((free k X).obj V).presheaf.germ V x hx (freeSection k V)) := by
  classical
  let Φ := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x
  have h0 : (skyscraperPresheaf x M).obj (op V) = M := ite_eq_left hx
  let e : ((stalk k x).obj ((free k X).obj V) ⟶ M) ≃ M :=
    ((Φ.homEquiv _ _).trans freeHomEquiv.toEquiv).trans (eqToIso h0).toLinearEquiv.toEquiv
  convert e.bijective using 1
  funext ψ
  obtain ⟨φ, rfl⟩ := (Φ.homEquiv _ _).symm.surjective ψ
  have h1 : (stalk k x).map φ ≫ Φ.counit.app M = (Φ.homEquiv _ _).symm φ :=
    (Φ.homEquiv_counit _ _ _).symm
  have h2 := ConcreteCategory.congr_hom
    (germ_skyscraperPresheafStalkOfSpecializes_hom x M specializes_rfl V hx) (freeHomEquiv φ)
  have h3 : e ((Φ.homEquiv _ _).symm φ) = eqToHom h0 (freeHomEquiv φ) := by
    change eqToHom h0 (freeHomEquiv (Φ.homEquiv _ _ ((Φ.homEquiv _ _).symm φ))) = _
    rw [Equiv.apply_symm_apply]
  rw [h3, ← h1]
  refine Eq.trans ?_ h2
  exact congrArg (Φ.counit.app M)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx φ.hom (freeSection k V))

end ModuleSheaf

/-! ### Moving points along the rays -/

namespace TopologicalCone

open ModuleSheaf

section Topology

variable {X : TopCat.{u}} (A : TopologicalCone X)

/-- The number `(1 - s) * t + s * t'`, between `t` and `t'`, in `(0, 1]`. -/
private noncomputable def mix (t t' : Set.Ioc (0 : ℝ) 1) (s : TopCat.I.{u}) : Set.Ioc (0 : ℝ) 1 :=
  ⟨(1 - TopCat.I.homeomorph s) * t + TopCat.I.homeomorph s * t', by
    have h := (TopCat.I.homeomorph s).2
    have ht := t.2
    have ht' := t'.2
    constructor
    · obtain h0 | h0 := h.1.eq_or_lt
      · simpa [← h0] using ht.1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h.2) ht.1.le) (mul_pos h0 ht'.1)
    · nlinarith [h.1, h.2, ht.2, ht'.2]⟩

private theorem mix_zero (t t' : Set.Ioc (0 : ℝ) 1) :
    mix t t' (TopCat.I.homeomorph.symm 0) = t := Subtype.ext (by simp [mix])

private theorem mix_one (t t' : Set.Ioc (0 : ℝ) 1) :
    mix t t' (TopCat.I.homeomorph.symm 1) = t' := Subtype.ext (by simp [mix])

private theorem continuous_mix : Continuous fun x : (Set.Ioc (0 : ℝ) 1 × Set.Ioc (0 : ℝ) 1) ×
    TopCat.I.{u} => mix x.1.1 x.1.2 x.2 := by
  unfold mix
  fun_prop

/-- The number `t = 1`. -/
private def oneIoc : Set.Ioc (0 : ℝ) 1 := ⟨1, Set.right_mem_Ioc.2 one_pos⟩

/-- The inclusion `b ↦ (b, 1)` of the base. -/
def baseIncl : TopCat.of A.base ⟶ A.raySpace :=
  TopCat.ofHom ⟨fun b => (b, ⟨1, Set.right_mem_Ioc.2 one_pos⟩), by fun_prop⟩

theorem baseIncl_rayProj : A.baseIncl ≫ A.rayProj = 𝟙 _ := rfl

theorem baseIncl_rayHom_apply (b : A.base) : (A.baseIncl ≫ A.rayHom) b = b := A.ray_one b

theorem isClosedEmbedding_baseIncl_rayHom : IsClosedEmbedding (A.baseIncl ≫ A.rayHom) := by
  have h : ⇑(A.baseIncl ≫ A.rayHom) = Subtype.val := funext A.baseIncl_rayHom_apply
  rw [h]
  exact A.isClosed_base.isClosedEmbedding_subtypeVal

theorem range_baseIncl_rayHom : Set.range (A.baseIncl ≫ A.rayHom) = A.base := by
  have h : ⇑(A.baseIncl ≫ A.rayHom) = Subtype.val := funext A.baseIncl_rayHom_apply
  rw [h, Subtype.range_val]

/-- **Sheaves on** `B × (0, 1]` **that come from the base**: the inverse image under the projection
does not change the extensions. -/
theorem bijective_extPullback_rayProj {k : Type u} [Ring k] (F G : ModuleSheaf k (TopCat.of A.base))
    (n : ℕ) : Function.Bijective (extPullback A.rayProj : Ext.{u} F G n → _) := by
  let h : TopCat.of (A.raySpace × TopCat.I.{u}) ⟶ A.raySpace :=
    TopCat.ofHom ⟨fun x => (x.1.1, mix x.1.2 oneIoc x.2),
      (continuous_fst.comp continuous_fst).prodMk (continuous_mix.comp
        (((continuous_snd.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd))⟩
  refine bijective_extPullback_of_homotopy A.baseIncl_rayProj h ?_ ?_ rfl F G n
  · ext x : 1
    exact Prod.ext rfl (mix_zero.{u} _ _)
  · ext x : 1
    exact Prod.ext rfl (mix_one.{u} _ _)

/-- The restriction to the base `t = 1` does not change the extensions of sheaves that come from the
base. -/
theorem bijective_extPullback_baseIncl {k : Type u} [Ring k] {F G : ModuleSheaf k A.raySpace}
    {F₀ G₀ : ModuleSheaf k (TopCat.of A.base)} (e : F ≅ (pullback k A.rayProj).obj F₀)
    (e' : G ≅ (pullback k A.rayProj).obj G₀) (n : ℕ) :
    Function.Bijective (extPullback A.baseIncl : Ext.{u} F G n → _) := by
  rw [bijective_extPullback_congr _ e e']
  have h1 := bijective_extPullback_id F₀ G₀ n
  rw [← A.baseIncl_rayProj, bijective_extPullback_comp_iff] at h1
  exact (Function.Bijective.of_comp_iff _ (A.bijective_extPullback_rayProj F₀ G₀ n)).1 h1

/-- The coordinates `ρ : B × (0, 1] ⟶ A` as a map to the cone. -/
def rayHomCarrier : A.raySpace ⟶ TopCat.of A.carrier :=
  TopCat.ofHom ⟨fun x => ⟨A.ray x, (A.ray_mem x).1⟩,
    A.isEmbedding_ray.continuous.subtype_mk _⟩

theorem rayHomCarrier_closedIncl : A.rayHomCarrier ≫ closedIncl A.carrier = A.rayHom := rfl

theorem range_rayHomCarrier : Set.range A.rayHomCarrier = Subtype.val ⁻¹' {A.vertex}ᶜ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (A.ray_mem y).2
  · intro hx
    have h : (x : X) ∈ Set.range A.ray := A.range_ray ▸ ⟨x.2, hx⟩
    obtain ⟨y, hy⟩ := h
    exact ⟨y, Subtype.ext hy⟩

theorem isOpenEmbedding_rayHomCarrier : IsOpenEmbedding A.rayHomCarrier where
  toIsEmbedding := IsEmbedding.of_comp A.rayHomCarrier.hom.continuous continuous_subtypeVal
    A.isEmbedding_ray
  isOpen_range := by
    rw [range_rayHomCarrier]
    exact A.isClosed_vertex.isOpen_compl.preimage continuous_subtypeVal

/-- The homotopy `((b, t), s) ↦ (b, ((1 - s) * ε + s) * t)` of `B × (0, 1]`. -/
private noncomputable def shrink (ε : Set.Ioc (0 : ℝ) 1) :
    TopCat.of (A.raySpace × TopCat.I.{u}) ⟶ A.raySpace :=
  TopCat.ofHom ⟨fun z => (z.1.1, mix ε oneIoc z.2 * z.1.2), by
    have h1 : Continuous fun z : A.raySpace × TopCat.I.{u} => mix ε oneIoc z.2 :=
      continuous_mix.comp ((continuous_const (y := (ε, oneIoc))).prodMk continuous_snd)
    have h2 : Continuous fun z : Set.Ioc (0 : ℝ) 1 × Set.Ioc (0 : ℝ) 1 => z.1 * z.2 :=
      Continuous.subtype_mk (by fun_prop) _
    exact (continuous_fst.comp continuous_fst).prodMk
      (h2.comp (h1.prodMk (continuous_snd.comp continuous_fst)))⟩

/-- **The homotopy** `(ρ(b, t), s) ↦ ρ(b, ((1 - s) * ε + s) * t)` of the cone, which fixes the
vertex. It goes from the contraction by the factor `ε`, for `s = 0`, to the identity, for `s = 1`.
-/
private theorem exists_homotopy (ε : Set.Ioc (0 : ℝ) 1) :
    ∃ h : TopCat.of (TopCat.of A.carrier × TopCat.I.{u}) ⟶ X,
      (∀ s, h (⟨A.vertex, A.vertex_mem⟩, s) = A.vertex) ∧
        ∀ y s, h (A.rayHomCarrier y, s) = A.ray (A.shrink ε (y, s)) := by
  classical
  let E : TopCat.{u} := TopCat.of A.carrier
  have hE (x : E) (hx : (x : X) ≠ A.vertex) : ∃ y, A.rayHomCarrier y = x :=
    (A.range_rayHomCarrier ▸ hx : x ∈ Set.range A.rayHomCarrier)
  let f (z : E × TopCat.I.{u}) : X := if hx : (z.1 : X) = A.vertex then A.vertex else
    A.ray ((hE z.1 hx).choose.1, mix ε oneIoc z.2 * (hE z.1 hx).choose.2)
  have hf0 (s) : f (⟨A.vertex, A.vertex_mem⟩, s) = A.vertex := dite_eq_left rfl
  have hf1 (y s) : f (A.rayHomCarrier y, s) = A.ray (A.shrink ε (y, s)) := by
    have hx : ((A.rayHomCarrier y : E) : X) ≠ A.vertex := (A.ray_mem y).2
    refine (dite_eq_right hx).trans ?_
    rw [A.isOpenEmbedding_rayHomCarrier.injective (hE (A.rayHomCarrier y) hx).choose_spec]
    rfl
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun ⟨x, s⟩ => ?_
    by_cases hx : (x : X) = A.vertex
    · -- near the vertex the homotopy does not increase the coordinate `t`
      obtain rfl : x = ⟨A.vertex, A.vertex_mem⟩ := Subtype.ext hx
      refine fun N hN => ?_
      rw [hf0] at hN
      obtain ⟨δ, hδ, h1⟩ := A.exists_ray_mem N hN
      have h2 : IsOpen {z : E × TopCat.I.{u} | (z.1 : X) ∉ A.ray '' {y | δ ≤ y.2}} :=
        (A.isClosed_image_ray δ hδ).isOpen_compl.preimage
          (continuous_subtypeVal.comp continuous_fst)
      refine Filter.mem_map.2 (Filter.mem_of_superset (h2.mem_nhds ?_) ?_)
      · rintro ⟨y, -, hy⟩
        exact (A.ray_mem y).2 hy
      · rintro ⟨x', s'⟩ hx'
        change f (x', s') ∈ N
        by_cases h3 : (x' : X) = A.vertex
        · obtain rfl : x' = ⟨A.vertex, A.vertex_mem⟩ := Subtype.ext h3
          rw [hf0]
          exact mem_of_mem_nhds hN
        · obtain ⟨y, rfl⟩ := hE x' h3
          rw [hf1]
          have h4 : (y.2 : ℝ) < δ := not_le.1 fun h => hx' ⟨y, h, rfl⟩
          refine h1 _ (le_trans ?_ h4.le)
          exact mul_le_of_le_one_left y.2.2.1.le (mix ε oneIoc s').2.2
    · obtain ⟨y, rfl⟩ := hE x hx
      have h1 : IsOpenEmbedding (Prod.map A.rayHomCarrier id : A.raySpace × TopCat.I.{u} → _) :=
        A.isOpenEmbedding_rayHomCarrier.prodMap IsOpenEmbedding.id
      refine (h1.continuousAt_iff (x := (y, s))).1 (Continuous.continuousAt ?_)
      have h2 : f ∘ Prod.map A.rayHomCarrier id = A.ray ∘ A.shrink ε :=
        funext fun z => hf1 z.1 z.2
      rw [h2]
      exact A.isEmbedding_ray.continuous.comp (A.shrink ε).hom.continuous
  exact ⟨TopCat.ofHom ⟨f, hf⟩, hf0, hf1⟩

end Topology

/-! ### Kernels and cokernels -/

section Kernel

variable {k : Type u} [Ring k] {X : TopCat.{u}} {A : TopologicalCone X}

/-- A morphism of conic sheaves is on `A \ {p}` the inverse image of a morphism of sheaves on the
base. -/
private theorem exists_pullback_map_eq {F G : ModuleSheaf k X} (hF : A.isConic k F)
    (hG : A.isConic k G) (φ : F ⟶ G) :
    ∃ (F₀ G₀ : ModuleSheaf k (TopCat.of A.base)) (ψ : F₀ ⟶ G₀)
      (e : (pullback k A.rayHom).obj F ≅ (pullback k A.rayProj).obj F₀)
      (e' : (pullback k A.rayHom).obj G ≅ (pullback k A.rayProj).obj G₀),
      (pullback k A.rayHom).map φ ≫ e'.hom = e.hom ≫ (pullback k A.rayProj).map ψ := by
  obtain ⟨F₀, ⟨e⟩⟩ := hF
  obtain ⟨G₀, ⟨e'⟩⟩ := hG
  obtain ⟨ψ, hψ⟩ := ((bijective_extPullback_zero_iff A.rayProj F₀ G₀).1
    (A.bijective_extPullback_rayProj F₀ G₀ 0)).2 (e.inv ≫ (pullback k A.rayHom).map φ ≫ e'.hom)
  exact ⟨F₀, G₀, ψ, e, e', by rw [hψ, e.hom_inv_id_assoc]⟩

/-- The kernel of a morphism of conic sheaves is conic. -/
theorem isConic_kernel {F G : ModuleSheaf k X} (hF : A.isConic k F) (hG : A.isConic k G)
    (φ : F ⟶ G) : A.isConic k (kernel φ) := by
  obtain ⟨F₀, G₀, ψ, e, e', h⟩ := exists_pullback_map_eq hF hG φ
  exact ⟨kernel ψ, ⟨PreservesKernel.iso (pullback k A.rayHom) φ ≪≫ kernel.mapIso _ _ e e' h ≪≫
    (PreservesKernel.iso (pullback k A.rayProj) ψ).symm⟩⟩

/-- The cokernel of a morphism of conic sheaves is conic. -/
theorem isConic_cokernel {F G : ModuleSheaf k X} (hF : A.isConic k F) (hG : A.isConic k G)
    (φ : F ⟶ G) : A.isConic k (cokernel φ) := by
  obtain ⟨F₀, G₀, ψ, e, e', h⟩ := exists_pullback_map_eq hF hG φ
  exact ⟨cokernel ψ, ⟨PreservesCokernel.iso (pullback k A.rayHom) φ ≪≫
    cokernel.mapIso _ _ e e' h ≪≫ (PreservesCokernel.iso (pullback k A.rayProj) ψ).symm⟩⟩

end Kernel

/-! ### The stalk at the vertex -/

section Vertex

variable {k : Type u} [Ring k] {X : TopCat.{u}} {A : TopologicalCone X}

/-- A class on the cone is zero if it is zero near the vertex. -/
private theorem ext_eq_zero_of_near_vertex {C : ModuleSheaf k X} (hC : A.conicOnRays k C)
    {V : ModuleCat.{u} k} {n : ℕ} (a : Ext.{u} ((const k X).obj V) C n) {N : Opens X}
    (hN : A.vertex ∈ N) (ha : extPullback (openIncl N) a = 0) : a = 0 := by
  obtain ⟨δ, hδ, h1⟩ := A.exists_ray_mem N (N.2.mem_nhds hN)
  let ε : Set.Ioc (0 : ℝ) 1 := ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _⟩
  obtain ⟨h, hv, hr⟩ := A.exists_homotopy ε
  let E : TopCat.{u} := TopCat.of A.carrier
  have hE (x : E) : x = ⟨A.vertex, A.vertex_mem⟩ ∨ ∃ y, A.rayHomCarrier y = x := by
    by_cases hx : (x : X) = A.vertex
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (A.range_rayHomCarrier ▸ hx : x ∈ Set.range A.rayHomCarrier)
  -- at the end `s = 0` the cone is mapped into `N`, at the end `s = 1` it is not moved
  have h0 (x : E) : (cylIncl E 0 ≫ h) x ∈ N := by
    change h (x, _) ∈ N
    obtain rfl | ⟨y, rfl⟩ := hE x
    · rwa [hv]
    · rw [hr]
      have h2 : A.shrink ε (y, TopCat.I.homeomorph.symm 0) = (y.1, ε * y.2) :=
        Prod.ext rfl (congrArg (· * y.2) (mix_zero.{u} _ _))
      rw [h2]
      exact h1 _ (le_trans (mul_le_of_le_one_right ε.2.1.le y.2.2.2) (min_le_left _ _))
  have h0' : cylIncl E 0 ≫ h =
      TopCat.ofHom ⟨fun x => ⟨(cylIncl E 0 ≫ h) x, h0 x⟩, by fun_prop⟩ ≫ openIncl N := rfl
  have h1' : cylIncl E 1 ≫ h = closedIncl A.carrier := by
    ext x : 1
    change h (x, _) = (x : X)
    obtain rfl | ⟨y, rfl⟩ := hE x
    · rw [hv]
    · rw [hr]
      exact congrArg A.ray (Prod.ext rfl
        ((congrArg (· * y.2) (mix_one.{u} _ _)).trans (one_mul y.2)))
  -- the inverse images of `C` under the homotopy and under the projection
  let J : TopCat.of (A.raySpace × TopCat.I.{u}) ⟶ TopCat.of (E × TopCat.I.{u}) :=
    TopCat.ofHom ⟨Prod.map A.rayHomCarrier id, by fun_prop⟩
  have hJ : IsOpenEmbedding J := A.isOpenEmbedding_rayHomCarrier.prodMap IsOpenEmbedding.id
  have hm : J ≫ h = A.shrink ε ≫ A.rayHom := by
    ext z : 1
    exact hr z.1 z.2
  have hm' : A.shrink ε ≫ A.rayProj = cylProj A.raySpace ≫ A.rayProj := rfl
  have hJ' : J ≫ cylProj E ≫ closedIncl A.carrier = cylProj A.raySpace ≫ A.rayHom := rfl
  have hrange : Set.range J = {z | (z.1 : X) ≠ A.vertex} := by
    ext ⟨x, s⟩
    constructor
    · rintro ⟨y, hy⟩
      have h2 : A.rayHomCarrier y.1 = x := congrArg Prod.fst hy
      exact h2 ▸ (A.ray_mem y.1).2
    · intro hx
      obtain ⟨y, hy⟩ := (hE x).resolve_left fun h2 => hx (congrArg Subtype.val h2)
      exact ⟨(y, s), Prod.ext hy rfl⟩
  obtain ⟨⟨G, ⟨e⟩⟩, hC'⟩ := hC
  obtain ⟨e'⟩ : Nonempty ((pullback k h).obj C ≅
      (pullback k (cylProj E)).obj ((pullback k (closedIncl A.carrier)).obj C)) := by
    refine nonempty_iso_of_isOpenEmbedding hJ ?_ ?_ ?_
    · refine supportedOn_mono ?_ _ (supportedOn_pullback h hC')
      rintro ⟨x, s⟩ hx
      rw [hrange]
      rintro h2
      obtain rfl : x = ⟨A.vertex, A.vertex_mem⟩ := Subtype.ext h2
      exact hx.2 (hv s)
    · refine supportedOn_mono ?_ _ (supportedOn_pullback _ (supportedOn_pullback _ hC'))
      rintro ⟨x, s⟩ hx
      rw [hrange]
      exact hx.2
    · exact ((pullbackComp k J h).app C).symm ≪≫
        eqToIso (congrArg (fun f => (pullback k f).obj C) hm) ≪≫
        (pullbackComp k (A.shrink ε) A.rayHom).app C ≪≫ (pullback k (A.shrink ε)).mapIso e ≪≫
        ((pullbackComp k (A.shrink ε) A.rayProj).app G).symm ≪≫
        eqToIso (congrArg (fun f => (pullback k f).obj G) hm') ≪≫
        (pullbackComp k (cylProj A.raySpace) A.rayProj).app G ≪≫
        (pullback k (cylProj A.raySpace)).mapIso e.symm ≪≫
        ((pullbackComp k (cylProj A.raySpace) A.rayHom).app C).symm ≪≫
        eqToIso (congrArg (fun f => (pullback k f).obj C) hJ'.symm) ≪≫
        (pullbackComp k J (cylProj E ≫ closedIncl A.carrier)).app C ≪≫
        (pullback k J).mapIso ((pullbackComp k (cylProj E) (closedIncl A.carrier)).app C)
  have h2 : extPullback (cylIncl E 0 ≫ h) a = 0 := by
    rw [h0', extPullback_comp_eq_zero_iff, ha, map_zero]
  rw [extPullback_cylIncl_comp_eq_zero_iff h
    ((constPullbackIso k h).app V ≪≫ ((constPullbackIso k (cylProj E)).app V).symm) e' a 0 1,
    h1'] at h2
  refine (bijective_extPullback_of_isClosedEmbedding (isClosedEmbedding_closedIncl A.carrier) _
    ?_ n).1 (h2.trans (map_zero _).symm)
  rw [range_closedIncl]
  exact supportedOn_mono Set.sdiff_subset _ hC'

/-- A class on the free sheaf on the whole space is zero near the vertex. -/
private theorem exists_extPullback_openIncl_eq_zero {C : ModuleSheaf k X} (hC : A.conicOnRays k C)
    {n : ℕ} (a : Ext.{u} ((free k X).obj ⊤) C n) :
    ∃ N : Opens X, A.vertex ∈ N ∧ extPullback (openIncl N) a = 0 := by
  cases n with
  | succ n =>
    obtain ⟨N, h, hN, h1⟩ := exists_free_map_comp_eq_zero (Opens.mem_top A.vertex)
      n.succ_ne_zero a
    exact ⟨N, hN, (extPullback_openIncl_eq_zero_iff h a).2 h1⟩
  | zero =>
    obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective a
    have h1 : IsZero ((stalk k A.vertex).obj C) := hC.2 _ fun h => h.2 rfl
    have : Subsingleton (C.presheaf.stalk A.vertex) := ModuleCat.subsingleton_of_isZero h1
    obtain ⟨N, hN, i, i', h2⟩ := C.presheaf.germ_eq A.vertex (Opens.mem_top _) (Opens.mem_top _)
      (freeHomEquiv φ) 0 (Subsingleton.elim _ _)
    refine ⟨N, hN, (extPullback_openIncl_eq_zero_iff le_top _).2 ?_⟩
    have h3 : (free k X).map (homOfLE le_top) ≫ φ = 0 := freeHomEquiv.injective <| by
      rw [freeHomEquiv_map_comp, map_zero]
      exact h2.trans (map_zero _)
    refine (Ext.mk₀_comp_mk₀ _ _).trans ?_
    rw [h3, Ext.mk₀_zero]

/-- The case `V = k` of `TopologicalCone.ext_const_eq_zero`. -/
private theorem ext_const_ring_eq_zero {C : ModuleSheaf k X} (hC : A.conicOnRays k C) {n : ℕ}
    (a : Ext.{u} ((const k X).obj (.of k k)) C n) : a = 0 := by
  obtain ⟨N, hN, h⟩ := exists_extPullback_openIncl_eq_zero hC
    ((Ext.mk₀ (freeTopIso k X).hom).comp a (zero_add n))
  refine ext_eq_zero_of_near_vertex hC a hN ?_
  rwa [extPullback_comp, extPullback_mk₀, Ext.mk₀_comp_eq_zero_iff_of_isIso] at h

/-- **There are no extensions of a constant sheaf** by a conic sheaf that is zero outside the cone
and at the vertex. -/
theorem ext_const_eq_zero {C : ModuleSheaf k X} (hC : A.conicOnRays k C) (V : ModuleCat.{u} k)
    {n : ℕ} (a : Ext.{u} ((ModuleSheaf.const k X).obj V) C n) : a = 0 := by
  -- the case of a free module
  have hfree (I : Type u) (n : ℕ)
      (a : Ext.{u} ((const k X).obj (∐ fun _ : I => ModuleCat.of k k)) C n) : a = 0 :=
    Ext.eq_zero_of_isColimit (isColimitCofanMkObjOfIsColimit (const k X) _ _
      (coproductIsCoproduct fun _ : I => ModuleCat.of k k)) a fun _ => ext_const_ring_eq_zero hC _
  -- `V` is a quotient of a free module
  have key (V : ModuleCat.{u} k) : ∃ S : ShortComplex (ModuleCat.{u} k), S.ShortExact ∧
      S.X₃ = V ∧ ∀ (n : ℕ) (a : Ext.{u} ((const k X).obj S.X₂) C n), a = 0 := by
    let π : (∐ fun _ : V => ModuleCat.of k k) ⟶ V :=
      Sigma.desc fun v => ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)
    have hπ : Epi π := (ModuleCat.epi_iff_surjective _).2 fun v => by
      have h : Sigma.ι (fun _ : V => ModuleCat.of k k) v ≫ π = _ := Sigma.ι_comp_desc _ _
      exact ⟨Sigma.ι (fun _ : V => ModuleCat.of k k) v (1 : k),
        (ConcreteCategory.congr_hom h (1 : k)).trans (one_smul k v)⟩
    exact ⟨ShortComplex.mk _ _ (kernel.condition π), { exact := ShortComplex.exact_kernel π }, rfl,
      fun n a => hfree V n a⟩
  induction n generalizing V with
  | zero =>
    obtain ⟨S, hS, rfl, h⟩ := key V
    have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi C ((const k X).map S.g)
      ((h 0 _).trans (h 0 _).symm)
  | succ n ih =>
    obtain ⟨S, hS, rfl, h⟩ := key V
    obtain ⟨b, rfl⟩ := Ext.contravariant_sequence_exact₃ (hS.map_of_exact (const k X)) C a
      (h (n + 1) _) (add_comm 1 n)
    rw [ih S.X₁ b, Ext.comp_zero]

/-- The exact sequence `0 ⟶ C ⟶ F ⟶ F^p ⟶ 0` for a conic sheaf `F` that is zero outside the cone:
`C` is the part of `F` outside the vertex `p`, and `F^p` is the restriction to `p`. -/
private theorem exists_shortExact_vertex {F : ModuleSheaf k X} (hF : A.conicOn k F) :
    ∃ S : ShortComplex (ModuleSheaf k X), S.ShortExact ∧ S.X₂ = F ∧ A.conicOnRays k S.X₁ ∧
      supportedOn k {A.vertex} S.X₃ ∧ IsIso ((stalk k A.vertex).map S.g) := by
  let Z : Closeds X := ⟨{A.vertex}, A.isClosed_vertex⟩
  let S := ShortComplex.mk _ _ (kernel.condition ((toRestrictClosed k Z).app F))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel _
      epi_g := inferInstanceAs (Epi ((toRestrictClosed k Z).app F)) }
  have h3 : supportedOn k {A.vertex} S.X₃ := supportedOn_restrictClosed Z F
  have hg : IsIso ((stalk k A.vertex).map S.g) := isIso_stalk_toRestrictClosed Z F rfl
  have hstalk (x : X) := hS.map_of_exact (stalk k x)
  refine ⟨S, hS, rfl, ⟨?_, fun x hx => ?_⟩, h3, hg⟩
  · exact isConic_kernel hF.1 (isConic_restrictClosed hF.1 (Z := Z)
      fun b t _ ht => ((A.ray_mem (b, t)).2 ht).elim) _
  · have := (hstalk x).mono_f
    by_cases hx' : x = A.vertex
    · -- at the vertex the map `F ⟶ S.X₃` is injective
      subst hx'
      refine (IsZero.iff_id_eq_zero _).2 ?_
      have h1 : (S.map (stalk k A.vertex)).f = 0 := by
        have : Mono (S.map (stalk k A.vertex)).g := inferInstanceAs (Mono ((stalk k _).map S.g))
        rw [← cancel_mono (S.map (stalk k A.vertex)).g, ShortComplex.zero, zero_comp]
      rw [← cancel_mono (S.map (stalk k A.vertex)).f, h1, comp_zero, comp_zero]
    · exact (hF.2 x fun h => hx ⟨h, hx'⟩).of_mono (S.map (stalk k x)).f

/-- **Extensions of a constant sheaf** by a conic sheaf that is zero outside the cone are the
extensions of the stalks at the vertex. The stalk of the constant sheaf is `V`, by
`ModuleSheaf.constStalkIso`. -/
theorem bijective_ext_const_stalk {F : ModuleSheaf k X} (hF : A.conicOn k F) (V : ModuleCat.{u} k)
    (n : ℕ) : Function.Bijective
      ((ModuleSheaf.stalk k A.vertex).mapExtAddHom ((ModuleSheaf.const k X).obj V) F n :
        Ext.{u} _ _ n → Ext.{u} _ _ n) := by
  obtain ⟨S, hS, rfl, h1, h3, hg⟩ := exists_shortExact_vertex hF
  let r : Ext.{u} ((const k X).obj V) S.X₂ n →+ Ext.{u} ((const k X).obj V) S.X₃ n :=
    (Ext.mk₀ S.g).postcomp _ (add_zero n)
  have hr : Function.Bijective r := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a h => ?_, fun a => ?_⟩
    · obtain ⟨c, rfl⟩ := Ext.covariant_sequence_exact₂ _ hS a h
      rw [ext_const_eq_zero h1 V c, Ext.zero_comp]
    · exact Ext.covariant_sequence_exact₃ _ hS a rfl (ext_const_eq_zero h1 V _)
  let e := Ext.congrIso (n := n) (Iso.refl ((stalk k A.vertex).obj ((const k X).obj V)))
    (asIso ((stalk k A.vertex).map S.g))
  have h : e ∘ (stalk k A.vertex).mapExtAddHom _ S.X₂ n =
      (stalk k A.vertex).mapExtAddHom _ S.X₃ n ∘ r := by
    funext a
    refine Eq.trans ?_ (Ext.mapExactFunctor_comp _ a (Ext.mk₀ S.g) (add_zero n)).symm
    rw [Ext.mapExactFunctor_mk₀]
    simp only [e, Function.comp_apply, Ext.congrIso_apply, Iso.refl_inv, Ext.mk₀_id_comp]
    rfl
  rw [← Function.Bijective.of_comp_iff' e.bijective, h]
  exact (bijective_mapExtAddHom_stalk A.isClosed_vertex _ h3 n).comp hr

/-- There are no extensions of positive degree of the constant sheaf of a projective module by a
conic sheaf that is zero outside the cone. For the module `k` this says that the cohomology of the
sheaf is zero in positive degrees. -/
theorem ext_const_eq_zero_of_projective {F : ModuleSheaf k X} (hF : A.conicOn k F)
    (V : ModuleCat.{u} k) [Projective V] {n : ℕ} (hn : n ≠ 0)
    (a : Ext.{u} ((const k X).obj V) F n) : a = 0 := by
  have hV : Projective ((𝟭 (ModuleCat.{u} k)).obj V) := ‹Projective V›
  have : Projective ((stalk k A.vertex).obj ((const k X).obj V)) :=
    Projective.of_iso ((constStalkIso k A.vertex).app V).symm hV
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (bijective_ext_const_stalk hF V (n + 1)).1
    ((Ext.eq_zero_of_projective _).trans (Ext.eq_zero_of_projective _).symm)

/-- **The global sections** of a conic sheaf that is zero outside the cone are the germs at the
vertex. -/
theorem bijective_germ_vertex {F : ModuleSheaf k X} (hF : A.conicOn k F) :
    Function.Bijective (F.presheaf.germ ⊤ A.vertex (Opens.mem_top _)) := by
  -- `Hom(P_X, F)` is the group of the maps between the stalks at the vertex
  have h1 : Function.Bijective fun φ : (const k X).obj (.of k k) ⟶ F =>
      (stalk k A.vertex).map φ := by
    have h : ((stalk k A.vertex).mapExtAddHom ((const k X).obj (.of k k)) F 0 :
        Ext.{u} _ _ 0 → Ext.{u} _ _ 0) ∘ Ext.homEquiv₀.symm =
        Ext.homEquiv₀.symm ∘ fun φ => (stalk k A.vertex).map φ :=
      funext fun φ => Ext.mapExactFunctor_mk₀ (stalk k A.vertex) φ
    rw [← Equiv.comp_bijective _ Ext.homEquiv₀.symm, ← h, Equiv.bijective_comp]
    exact bijective_ext_const_stalk hF (.of k k) 0
  have h2 : Function.Bijective fun φ : (free k X).obj ⊤ ⟶ F => (stalk k A.vertex).map φ := by
    let e := (stalk k A.vertex).mapIso (freeTopIso k X)
    convert (e.homCongr (Iso.refl _)).symm.bijective.comp
      (h1.comp ((freeTopIso k X).homCongr (Iso.refl F)).bijective) using 1
    funext φ
    simp [e, ← Functor.map_comp]
  have h3 := bijective_apply_germ_freeSection (k := k) (Opens.mem_top A.vertex)
    ((stalk k A.vertex).obj F)
  refine (Function.Bijective.of_comp_iff _ (freeHomEquiv (k := k)).bijective).1 ?_
  have h4 : F.presheaf.germ ⊤ A.vertex (Opens.mem_top _) ∘ freeHomEquiv =
      (fun ψ => ψ (((free k X).obj ⊤).presheaf.germ ⊤ A.vertex (Opens.mem_top _)
        (freeSection k ⊤))) ∘ fun φ : (free k X).obj ⊤ ⟶ F => (stalk k A.vertex).map φ :=
    funext fun φ => (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ A.vertex (Opens.mem_top _)
      φ.hom (freeSection k ⊤)).symm
  exact h4 ▸ h3.comp h2

end Vertex

/-! ### Vanishing relative to the base -/

section Base

variable {k : Type u} [Ring k] {X : TopCat.{u}} {A : TopologicalCone X}

/-- The restriction to the base does not change the extensions of conic sheaves, if the first one is
zero at the vertex. -/
private theorem bijective_extPullback_base {C F : ModuleSheaf k X} (hC : A.conicOnRays k C)
    (hF : A.conicOn k F) (n : ℕ) :
    Function.Bijective (extPullback (A.baseIncl ≫ A.rayHom) : Ext.{u} C F n → _) := by
  have h1 : Function.Bijective (extPullback A.rayHom : Ext.{u} C F n → _) := by
    rw [← A.rayHomCarrier_closedIncl, bijective_extPullback_comp_iff]
    refine (bijective_extPullback_of_isOpenEmbedding A.isOpenEmbedding_rayHomCarrier ?_ _ n).comp
      (bijective_extPullback_of_isClosedEmbedding (isClosedEmbedding_closedIncl A.carrier) C ?_ n)
    · rw [A.range_rayHomCarrier]
      have h : closedIncl A.carrier ⁻¹' ((A.carrier : Set X) \ {A.vertex}) ⊆
          (Subtype.val ⁻¹' {A.vertex}ᶜ : Set (TopCat.of A.carrier)) := fun x hx => hx.2
      exact supportedOn_mono h _ (supportedOn_pullback _ hC.2)
    · rw [range_closedIncl]
      exact hF.2
  obtain ⟨⟨C₀, ⟨e⟩⟩, -⟩ := hC
  obtain ⟨⟨F₀, ⟨e'⟩⟩, -⟩ := hF
  rw [bijective_extPullback_comp_iff]
  exact (A.bijective_extPullback_baseIncl e e' n).comp h1

/-- **Vanishing relative to the base.** Let `F` be a conic sheaf that is zero outside the cone, and
let `φ : E ⟶ F` be the part of `F` outside the base: `E` is zero at the points of the base, and `φ`
is an isomorphism on the other stalks. Then there are no extensions of `C` by `E`, for every conic
sheaf `C` that is zero outside the cone and at the vertex. -/
theorem ext_eq_zero_of_supportedOn_compl_base {C E F : ModuleSheaf k X} (hC : A.conicOnRays k C)
    (hF : A.conicOn k F) (hE : ModuleSheaf.supportedOn k A.baseᶜ E) (φ : E ⟶ F)
    (hφ : ∀ x ∉ A.base, IsIso ((ModuleSheaf.stalk k x).map φ)) {n : ℕ} (a : Ext.{u} C E n) :
    a = 0 := by
  have hmono : Mono φ := (mono_iff_stalk φ).2 fun x => by
    by_cases hx : x ∈ A.base
    · exact ⟨fun _ _ _ => (hE x fun h => h hx).eq_of_tgt _ _⟩
    · have := hφ x hx
      infer_instance
  let S := ShortComplex.mk _ _ (cokernel.condition φ)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel φ, mono_f := hmono }
  have hstalk (x : X) := hS.map_of_exact (stalk k x)
  let b := A.baseIncl ≫ A.rayHom
  -- the quotient is `F` at the points of the base and zero at the other points
  have h3 : supportedOn k (Set.range b) S.X₃ := by
    rw [A.range_baseIncl_rayHom]
    intro x hx
    have := (hstalk x).epi_g
    have h1 : Epi (S.map (stalk k x)).f := by
      have := hφ x hx
      exact inferInstanceAs (Epi ((stalk k x).map φ))
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have h2 : (S.map (stalk k x)).g = 0 := by
      rw [← cancel_epi (S.map (stalk k x)).f, ShortComplex.zero, comp_zero]
    rw [← cancel_epi (S.map (stalk k x)).g, h2, zero_comp, zero_comp]
  have hg : IsIso ((pullback k b).map S.g) := by
    rw [isIso_iff_stalk]
    intro y
    refine (isIso_stalk_pullback_map_iff b y S.g).2 ?_
    have hy : b y ∈ A.base := by
      rw [show b y = (y : X) from A.baseIncl_rayHom_apply y]
      exact y.2
    have := (hstalk (b y)).epi_g
    have : Mono (S.map (stalk k (b y))).g :=
      (hstalk (b y)).exact.mono_g ((hE _ fun h => h hy).eq_of_src _ _)
    exact isIso_of_mono_of_epi (S.map (stalk k (b y))).g
  -- so `Extⁿ(C, F) ⟶ Extⁿ(C, F / E)` is bijective
  have hr (n : ℕ) : Function.Bijective fun a : Ext.{u} C S.X₂ n =>
      a.comp (Ext.mk₀ S.g) (add_zero n) := by
    let e := Ext.congrIso (n := n) (Iso.refl ((pullback k b).obj C))
      (asIso ((pullback k b).map S.g))
    have h : extPullback b ∘ (fun a : Ext.{u} C S.X₂ n => a.comp (Ext.mk₀ S.g) (add_zero n)) =
        e ∘ extPullback b := by
      funext a
      refine (extPullback_comp b a (Ext.mk₀ S.g) (add_zero n)).trans ?_
      rw [extPullback_mk₀]
      simp [e, Ext.congrIso_apply]
    rw [← Function.Bijective.of_comp_iff'
      (bijective_extPullback_of_isClosedEmbedding A.isClosedEmbedding_baseIncl_rayHom C h3 n), h]
    exact e.bijective.comp (bijective_extPullback_base hC hF n)
  have h1 : a.comp (Ext.mk₀ S.f) (add_zero n) = 0 := (hr n).1 <| by
    change (a.comp (Ext.mk₀ S.f) (add_zero n)).comp (Ext.mk₀ S.g) (add_zero n) =
      (0 : Ext.{u} C S.X₂ n).comp (Ext.mk₀ S.g) (add_zero n)
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero,
      Ext.zero_comp]
  cases n with
  | zero => exact (injective_iff_map_eq_zero _).1 (Ext.postcomp_mk₀_injective_of_mono C S.f) a h1
  | succ n =>
    obtain ⟨c, rfl⟩ := Ext.covariant_sequence_exact₁ C hS a h1 rfl
    obtain ⟨d, rfl⟩ := (hr n).2 c
    change (d.comp (Ext.mk₀ S.g) (add_zero n)).comp hS.extClass rfl = 0
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

end Base

end TopologicalCone
