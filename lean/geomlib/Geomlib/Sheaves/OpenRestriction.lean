/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.SheafPullback
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Topology.Sheaves.MayerVietoris

/-!
# Open subsets, the extension by zero, and the free sheaves `P_V`

Let `j : O ⟶ X` be an open embedding. The restriction `j⁻¹` of sheaves of `k`-modules has an exact
left adjoint `j_!`, the extension by zero. So `j⁻¹` preserves injective sheaves, and
`Extⁿ(C, G) ≅ Extⁿ(j⁻¹ C, j⁻¹ G)` if `C` is zero outside `O`.

For an open set `V` let `P_V` be the free sheaf on `V`: `Hom(P_V, K) = K(V)`. Its stalks are `k` at
the points of `V` and zero outside, and `Extⁿ(P_V, K)` is the cohomology of `V` with coefficients in
`K`. The file has the properties of `P_V` that are needed for computations with extensions: the
inverse image, the exact sequence for two open sets, and the vanishing of classes near each point.

## Main definitions

* `ModuleSheaf.extendZero k hj`: the extension by zero `j_!`.
* `ModuleSheaf.free k X`: the sheaf `P_V` as a functor of `V`.
* `ModuleSheaf.pullbackSection f s`: the inverse image of a section.
* `ModuleSheaf.freeShortComplex k U V`: the sequence `0 → P_{U ∩ V} → P_U ⊕ P_V → P_{U ∪ V} → 0`.

## Main results

* `CategoryTheory.Abelian.Ext.exists_mk₀_comp_eq_zero`,
  `CategoryTheory.Abelian.Ext.eq_zero_of_isColimit`: local vanishing, and classes on a coproduct,
  in an abelian category with enough injectives.
* `ModuleSheaf.isIso_extendZeroAdj_unit`, `ModuleSheaf.supportedOn_extendZero`: the stalks of
  `j_! K`.
* `ModuleSheaf.bijective_extPullback_of_isOpenEmbedding`: `Extⁿ(C, G) ≅ Extⁿ(j⁻¹ C, j⁻¹ G)`.
* `ModuleSheaf.freeHomEquiv`: `Hom(P_V, K) = K(V)`.
* `ModuleSheaf.freePullbackIso`: `f⁻¹ P_V = P_{f⁻¹ V}`.
* `ModuleSheaf.shortExact_freeShortComplex`: the sequence for two open sets is exact.
* `ModuleSheaf.exists_free_map_comp_eq_zero`: a class of positive degree is zero near each point.
* `ModuleSheaf.nonempty_ext_free_equiv`: `Extⁿ(P_V, K)` is the cohomology of `V` with coefficients
  in `K`.
* `ModuleSheaf.exists_extClass_comp_eq`, `ModuleSheaf.bijective_extClass_comp`: the Mayer–Vietoris
  sequence of two open sets.
* `ModuleSheaf.nonempty_mayerVietoris_equiv`: let `X = U ∪ V`. If `U` and `V` have no cohomology in
  the degrees `n` and `n + 1`, then `Hⁿ(U ∩ V) ≅ Hⁿ⁺¹(X)`.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian

universe w v u

/-! ### Two lemmas on extensions -/

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The composition with an isomorphism does not change the vanishing of a class. -/
theorem mk₀_comp_eq_zero_iff_of_isIso {F F' G : C} (φ : F ⟶ F') [IsIso φ] {n : ℕ}
    (a : Ext.{w} F' G n) : (mk₀ φ).comp a (zero_add n) = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, comp_zero]⟩
  rw [← mk₀_id_comp a, ← IsIso.inv_hom_id φ, ← mk₀_comp_mk₀, comp_assoc_of_second_deg_zero, h,
    comp_zero]

variable [EnoughInjectives C]

/-- An extension class of positive degree comes from a class of degree one less. -/
private theorem exists_shift {P K : C} {n : ℕ} (α : Ext.{w} P K (n + 1)) :
    ∃ (S : ShortComplex C) (hS : S.ShortExact) (_ : Injective S.X₂) (e : S.X₁ = K)
      (β : Ext.{w} P S.X₃ n), e ▸ β.comp hS.extClass rfl = α := by
  let I : InjectivePresentation K := Classical.arbitrary _
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel I.f) }
  have : Injective S.X₂ := I.injective
  obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₁ P hS α (Ext.eq_zero_of_injective _) rfl
  exact ⟨S, hS, this, rfl, β, hβ⟩

/-- **Local vanishing.** Let `φ i : Q i ⟶ P` be morphisms such that for every epimorphism
`g : I ⟶ K` and every `f : P ⟶ K` one of the compositions `φ i ≫ f` lifts to `I`. Then every class
of positive degree on `P` becomes zero on one of the objects `Q i`. -/
theorem exists_mk₀_comp_eq_zero {P : C} {ι : Type*} {Q : ι → C} (φ : ∀ i, Q i ⟶ P)
    (h : ∀ ⦃I K : C⦄ (g : I ⟶ K) [Epi g] (f : P ⟶ K), ∃ i, ∃ l : Q i ⟶ I, l ≫ g = φ i ≫ f)
    {n : ℕ} (hn : n ≠ 0) {K : C} (α : Ext.{w} P K n) :
    ∃ i, (mk₀ (φ i)).comp α (zero_add _) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n generalizing K with
  | zero =>
    obtain ⟨S, hS, _, rfl, β, rfl⟩ := exists_shift α
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
    have := hS.epi_g
    obtain ⟨i, l, hl⟩ := h S.g f
    refine ⟨i, ?_⟩
    simp only
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← hl, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    obtain ⟨S, hS, _, rfl, β, rfl⟩ := exists_shift α
    obtain ⟨i, hi⟩ := ih β
    refine ⟨i, ?_⟩
    simp only
    rw [← Ext.comp_assoc _ _ _ (zero_add _) rfl (by lia), hi, Ext.zero_comp]

/-- **Extensions of a coproduct**: a class is zero if its restrictions to the summands are zero. -/
theorem eq_zero_of_isColimit {ι : Type*} {Q : ι → C} {c : Cofan Q} (hc : IsColimit c) {n : ℕ}
    {K : C} (α : Ext.{w} c.pt K n) (hα : ∀ i, (mk₀ (c.inj i)).comp α (zero_add _) = 0) :
    α = 0 := by
  induction n generalizing K with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 α
    rw [Cofan.IsColimit.hom_ext hc f 0 fun i => ?_, Ext.mk₀_zero]
    have := hα i
    rwa [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff, ← Limits.comp_zero (f := c.inj i)] at this
  | succ n ih =>
    obtain ⟨S, hS, _, rfl, β, rfl⟩ := exists_shift α
    simp only at hα ⊢
    -- the restrictions of `β` come from the injective object
    have h (i) : ∃ γ : Ext.{w} (Q i) S.X₂ n,
        γ.comp (Ext.mk₀ S.g) (add_zero n) = (Ext.mk₀ (c.inj i)).comp β (zero_add n) :=
      Ext.covariant_sequence_exact₃ _ hS _ rfl (by
        rw [Ext.comp_assoc _ _ _ (zero_add _) rfl (by lia)]; exact hα i)
    choose γ hγ using h
    obtain ⟨δ, hδ⟩ : ∃ δ : Ext.{w} c.pt S.X₂ n,
        ∀ i, (Ext.mk₀ (c.inj i)).comp δ (zero_add n) = γ i := by
      cases n with
      | zero =>
        choose f hf using fun i => (Ext.mk₀_bijective _ _).2 (γ i)
        exact ⟨Ext.mk₀ (Cofan.IsColimit.desc hc f), fun i => by
          rw [Ext.mk₀_comp_mk₀, Cofan.IsColimit.fac, hf]⟩
      | succ n => exact ⟨0, fun i => (Ext.comp_zero ..).trans (Ext.eq_zero_of_injective _).symm⟩
    have hβ : β = δ.comp (Ext.mk₀ S.g) (add_zero n) := by
      refine sub_eq_zero.1 (ih _ fun i => ?_)
      rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, ← hγ, ← hδ,
        Ext.comp_assoc_of_third_deg_zero, add_neg_cancel]
    rw [hβ, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

end CategoryTheory.Abelian.Ext

namespace ModuleSheaf

variable {k : Type u} [Ring k] {X Y O : TopCat.{u}}

/-! ### Open embeddings and the extension by zero -/

section Open

variable {j : O ⟶ X} (hj : IsOpenEmbedding j)

include hj in
/-- The restriction to an open subset has a left adjoint. -/
theorem isRightAdjoint_pullback : (pullback k j).IsRightAdjoint := by
  have := hj.functor_isContinuous
  have h : (hj.sheafPullback (ModuleCat.{u} k)).IsRightAdjoint :=
    inferInstanceAs (hj.functor.sheafPushforwardContinuous _ _ _).IsRightAdjoint
  exact Functor.isRightAdjoint_of_iso (hj.sheafPullbackIso (ModuleCat.{u} k)).symm

variable (k) in
/-- **The extension by zero** `j_!` of sheaves on the open subset `O` to sheaves on `X`. -/
noncomputable def extendZero : ModuleSheaf k O ⥤ ModuleSheaf k X :=
  haveI := isRightAdjoint_pullback (k := k) hj
  (pullback k j).leftAdjoint

variable (k) in
/-- The extension by zero is left adjoint to the restriction. -/
noncomputable def extendZeroAdj : extendZero k hj ⊣ pullback k j :=
  haveI := isRightAdjoint_pullback (k := k) hj
  Adjunction.ofIsRightAdjoint (pullback k j)

/-- `j⁻¹ j_! K = K`. By `pullbackStalkIso` this gives the stalks of `j_! K` at the points of `O`. -/
theorem isIso_extendZeroAdj_unit : IsIso (extendZeroAdj k hj).unit := by
  have h : IsIso (adj k j).counit := by
    have := isIso_counit_app_of_isInducing (k := k) hj.isInducing
    exact NatIso.isIso_of_isIso_app _
  exact (Adjunction.Triple.mk (extendZeroAdj k hj) (adj k j)).isIso_unit_iff_isIso_counit.2 h

/-- The stalks of the extension by zero at the points of `O`. -/
noncomputable def extendZeroStalkIso (y : O) : extendZero k hj ⋙ stalk k (j y) ≅ stalk k y :=
  haveI := isIso_extendZeroAdj_unit (k := k) hj
  Functor.isoWhiskerLeft (extendZero k hj) (pullbackStalkIso k j y).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso (extendZeroAdj k hj).unit).symm (stalk k y) ≪≫
        (stalk k y).leftUnitor

/-- The stalks of the extension by zero outside `O` are zero. -/
theorem supportedOn_extendZero (K : ModuleSheaf k O) :
    supportedOn k (Set.range j) ((extendZero k hj).obj K) := by
  classical
  intro x hx
  let M := (stalk k x).obj ((extendZero k hj).obj K)
  let A := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x
  -- the skyscraper sheaf at `x` is zero on `O`
  have h0 : IsZero ((pullback k j).obj ((skyscraperSheafFunctor x).obj M)) := by
    rw [isZero_iff_stalk]
    intro y
    refine IsZero.of_iso ?_ ((pullbackStalkIso k j y).app _)
    have h1 : ¬ x ⤳ j y := fun h => hx (h.mem_open hj.isOpen_range ⟨y, rfl⟩)
    exact (isZero_zero _).of_iso
      ((skyscraperPresheafStalkOfNotSpecializes x M h1).trans HasZeroObject.zeroIsoTerminal.symm)
  have h1 (φ ψ : M ⟶ M) : φ = ψ := by
    refine (A.homEquiv _ _).injective ?_
    exact ((extendZeroAdj k hj).homEquiv _ _).injective (h0.eq_of_tgt _ _)
  exact (IsZero.iff_id_eq_zero _).2 (h1 _ _)

private theorem preservesFiniteColimits_extendZero : PreservesFiniteColimits (extendZero k hj) :=
  haveI := (extendZeroAdj k hj).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits.{u, u} _

theorem preservesMonomorphisms_extendZero : (extendZero k hj).PreservesMonomorphisms where
  preserves {K K'} φ _ := by
    rw [mono_iff_stalk]
    intro x
    by_cases hx : x ∈ Set.range j
    · obtain ⟨y, rfl⟩ := hx
      have := Functor.PreservesMonomorphisms.of_iso (extendZeroStalkIso (k := k) hj y).symm
      exact inferInstanceAs (Mono ((extendZero k hj ⋙ stalk k (j y)).map φ))
    · exact ⟨fun _ _ _ => (supportedOn_extendZero hj K x hx).eq_of_tgt _ _⟩

private theorem preservesFiniteLimits_extendZero : PreservesFiniteLimits (extendZero k hj) := by
  have : (extendZero k hj).Additive := (extendZeroAdj k hj).left_adjoint_additive
  have := preservesFiniteColimits_extendZero (k := k) hj
  have := preservesMonomorphisms_extendZero (k := k) hj
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun S hS => ?_
  have := hS.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).1 inferInstance S hS).1,
    inferInstance⟩

section Instances

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {i : TopCat.of S ⟶ TopCat.of T}
  (hi : IsOpenEmbedding i)

/-- The extension by zero is exact. -/
instance : PreservesFiniteLimits (extendZero k hi) := preservesFiniteLimits_extendZero hi

instance : PreservesFiniteColimits (extendZero k hi) := preservesFiniteColimits_extendZero hi

instance : (extendZero k hi).Additive := (extendZeroAdj k hi).left_adjoint_additive

end Instances

/-- `j_! j⁻¹ C = C` if the stalks of `C` outside `O` are zero. -/
theorem isIso_extendZeroAdj_counit_app {C : ModuleSheaf k X}
    (hC : supportedOn k (Set.range j) C) : IsIso ((extendZeroAdj k hj).counit.app C) := by
  have := isIso_extendZeroAdj_unit (k := k) hj
  rw [isIso_iff_stalk]
  intro x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    rw [← isIso_stalk_pullback_map_iff]
    have h : IsIso ((extendZeroAdj k hj).unit.app ((pullback k j).obj C) ≫
        (pullback k j).map ((extendZeroAdj k hj).counit.app C)) := by
      rw [Adjunction.right_triangle_components]
      exact IsIso.id _
    have := IsIso.of_isIso_comp_left ((extendZeroAdj k hj).unit.app ((pullback k j).obj C))
      ((pullback k j).map ((extendZeroAdj k hj).counit.app C))
    exact Functor.map_isIso (stalk k y) _
  · exact (supportedOn_extendZero hj _ x hx).isIso (hC x hx) _

include hj in
/-- The restriction of an injective sheaf to an open subset is injective. -/
theorem preservesInjectiveObjects_pullback : (pullback k j).PreservesInjectiveObjects :=
  haveI := preservesMonomorphisms_extendZero (k := k) hj
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (extendZeroAdj k hj)

include hj in
/-- **Extensions and open subsets**: if the sheaf `C` is zero outside the open subset `O`, then
`Extⁿ(C, G)` is the group of the extensions of the restrictions to `O`. -/
theorem bijective_extPullback_of_isOpenEmbedding {C : ModuleSheaf k X}
    (hC : supportedOn k (Set.range j) C) (G : ModuleSheaf k X) (n : ℕ) :
    Function.Bijective (extPullback j : Ext.{u} C G n → _) := by
  have := isIso_extendZeroAdj_counit_app hj hC
  let e := (extendZeroAdj k hj).extEquiv (X := (pullback k j).obj C) (Y := G) (n := n)
  let e' := Ext.congrIso (n := n) (asIso ((extendZeroAdj k hj).counit.app C)).symm (Iso.refl G)
  have h : (extPullback j : Ext.{u} C G n → _) = e ∘ e' := by
    funext a
    have h1 : e' a = (Ext.mk₀ ((extendZeroAdj k hj).counit.app C)).comp a (zero_add n) := by
      simp [e', Ext.congrIso_apply]
    refine Eq.symm (((extendZeroAdj k hj).extEquiv_apply _).trans ?_)
    rw [h1, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      Adjunction.right_triangle_components]
    exact Ext.mk₀_id_comp _
  rw [h]
  exact e.bijective.comp e'.bijective

include hj in
private theorem extPullback_eq_zero_iff {C : ModuleSheaf k X} (hC : supportedOn k (Set.range j) C)
    {G : ModuleSheaf k X} {n : ℕ} (a : Ext.{u} C G n) : extPullback j a = 0 ↔ a = 0 :=
  map_eq_zero_iff _ (bijective_extPullback_of_isOpenEmbedding hj hC G n).1

private theorem extPullback_mk₀_comp_eq_zero_iff {f : X ⟶ Y} {C F : ModuleSheaf k Y} (φ : C ⟶ F)
    [IsIso ((pullback k f).map φ)] {G : ModuleSheaf k Y} {n : ℕ} (a : Ext.{u} F G n) :
    extPullback f ((Ext.mk₀ φ).comp a (zero_add n)) = 0 ↔ extPullback f a = 0 := by
  rw [extPullback_comp, extPullback_mk₀]
  exact Ext.mk₀_comp_eq_zero_iff_of_isIso _ _

include hj in
/-- The restriction of a class to an open subset, in terms of a sheaf that is zero outside. -/
theorem extPullback_eq_zero_iff_of_isOpenEmbedding {C F : ModuleSheaf k X}
    (hC : supportedOn k (Set.range j) C) (φ : C ⟶ F) [IsIso ((pullback k j).map φ)]
    {G : ModuleSheaf k X} {n : ℕ} (a : Ext.{u} F G n) :
    extPullback j a = 0 ↔ (Ext.mk₀ φ).comp a (zero_add n) = 0 := by
  exact (extPullback_mk₀_comp_eq_zero_iff φ a).symm.trans (extPullback_eq_zero_iff hj hC _)

end Open

/-! ### The free sheaf on an open set -/

section Free

variable (k X) in
/-- The free sheaf `P_V` on an open set `V`, as a functor of `V`. -/
noncomputable def free : Opens X ⥤ ModuleSheaf k X :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free k) ⋙
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)

variable (k) in
/-- The canonical section of `P_V` on `V`. -/
noncomputable def freeSection (V : Opens X) : ((free k X).obj V).obj.obj (op V) :=
  (toSheafify (Opens.grothendieckTopology X) (yoneda.obj V ⋙ ModuleCat.free k)).app (op V)
    (ModuleCat.freeMk (𝟙 V))

private theorem bijective_freeSection (V : Opens X) (K : ModuleSheaf k X) :
    Function.Bijective fun φ : (free k X).obj V ⟶ K => φ.hom.app (op V) (freeSection k V) :=
  (((sheafificationAdjunction _ _).homEquiv _ _).trans
    ((((ModuleCat.adj k).whiskerRight _).homEquiv _ _).trans yonedaEquiv)).bijective

/-- `Hom(P_V, K) = K(V)`: a morphism corresponds to its value at the canonical section. -/
noncomputable def freeHomEquiv {V : Opens X} {K : ModuleSheaf k X} :
    ((free k X).obj V ⟶ K) ≃+ K.obj.obj (op V) :=
  { Equiv.ofBijective _ (bijective_freeSection V K) with
    map_add' := fun _ _ => rfl }

theorem freeHomEquiv_apply {V : Opens X} {K : ModuleSheaf k X} (φ : (free k X).obj V ⟶ K) :
    freeHomEquiv φ = φ.hom.app (op V) (freeSection k V) := rfl

/-- `freeHomEquiv` is natural in the sheaf. -/
theorem freeHomEquiv_comp {V : Opens X} {K K' : ModuleSheaf k X} (φ : (free k X).obj V ⟶ K)
    (ψ : K ⟶ K') : freeHomEquiv (φ ≫ ψ) = ψ.hom.app (op V) (freeHomEquiv φ) := rfl

/-- The map `P_V ⟶ P_W` sends the canonical section to the restriction of the canonical section. -/
theorem free_map_freeSection {V W : Opens X} (h : V ⟶ W) :
    ((free k X).map h).hom.app (op V) (freeSection k V) =
      ((free k X).obj W).obj.map h.op (freeSection k W) := by
  let J := Opens.grothendieckTopology X
  let α : yoneda.obj V ⋙ ModuleCat.free k ⟶ yoneda.obj W ⋙ ModuleCat.free k :=
    Functor.whiskerRight (yoneda.map h) _
  have h1 := ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.app (op V)) (toSheafify_naturality J α)) (ModuleCat.freeMk (𝟙 V))
  have h2 := ConcreteCategory.congr_hom
    ((toSheafify J (yoneda.obj W ⋙ ModuleCat.free k)).naturality h.op) (ModuleCat.freeMk (𝟙 W))
  refine h1.symm.trans (Eq.trans ?_ h2)
  refine congrArg ((toSheafify J (yoneda.obj W ⋙ ModuleCat.free k)).app (op V)) ?_
  refine (ModuleCat.free_map_apply _ _).trans (Eq.trans ?_ (ModuleCat.free_map_apply _ _).symm)
  exact congrArg ModuleCat.freeMk (Subsingleton.elim (α := (V ⟶ W)) _ _)

/-- `freeHomEquiv` is natural in the open set. -/
theorem freeHomEquiv_map_comp {V W : Opens X} (h : V ⟶ W) {K : ModuleSheaf k X}
    (φ : (free k X).obj W ⟶ K) :
    freeHomEquiv ((free k X).map h ≫ φ) = K.obj.map h.op (freeHomEquiv φ) := by
  rw [freeHomEquiv_comp, freeHomEquiv_apply, free_map_freeSection, freeHomEquiv_apply]
  exact NatTrans.naturality_apply φ.hom h.op (freeSection k W)

/-- Two morphisms on `P_V` are equal if they agree at the canonical section. -/
theorem free_hom_ext {V : Opens X} {K : ModuleSheaf k X} {φ ψ : (free k X).obj V ⟶ K}
    (h : φ.hom.app (op V) (freeSection k V) = ψ.hom.app (op V) (freeSection k V)) : φ = ψ :=
  freeHomEquiv.injective h

/-- The stalks of `P_V` outside `V` are zero. -/
theorem supportedOn_free (V : Opens X) : supportedOn k (V : Set X) ((free k X).obj V) := by
  classical
  intro x hx
  let M := (stalk k x).obj ((free k X).obj V)
  let A := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x
  have h0 : Subsingleton (((skyscraperSheafFunctor x).obj M).obj.obj (op V)) :=
    ModuleCat.subsingleton_of_isZero (isTerminalSkyscraperSheafObjObjOfNotMem hx).isZero
  have h1 (φ ψ : M ⟶ M) : φ = ψ :=
    (A.homEquiv _ _).injective (freeHomEquiv.injective (h0.elim _ _))
  exact (IsZero.iff_id_eq_zero _).2 (h1 _ _)

/-- The map `P_V ⟶ P_W` is bijective on the stalks at the points of `V`. -/
theorem isIso_stalk_free_map {V W : Opens X} (h : V ⟶ W) {x : X} (hx : x ∈ V) :
    IsIso ((stalk k x).map ((free k X).map h)) := by
  classical
  let A := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x
  refine isIso_of_coyoneda_map_bijective _ fun M => ?_
  have h1 : IsIso (((skyscraperSheafFunctor x).obj M).obj.map h.op) := by
    have h0 : (skyscraperPresheaf x M).obj (op W) = (skyscraperPresheaf x M).obj (op V) :=
      (ite_eq_left (h.le hx)).trans (ite_eq_left hx).symm
    have h1 : (skyscraperPresheaf x M).map h.op = eqToHom h0 := dite_eq_left hx
    exact h1 ▸ (eqToIso h0).isIso_hom
  have h2 := (ConcreteCategory.isIso_iff_bijective _).1 h1
  have h3 : (fun φ : (stalk k x).obj ((free k X).obj W) ⟶ M =>
      (stalk k x).map ((free k X).map h) ≫ φ) =
      (A.homEquiv _ _).symm ∘ freeHomEquiv.symm ∘
        ((skyscraperSheafFunctor x).obj M).obj.map h.op ∘ freeHomEquiv ∘ A.homEquiv _ _ := by
    funext φ
    rw [Function.comp_apply, Equiv.eq_symm_apply, A.homEquiv_naturality_left]
    exact (AddEquiv.eq_symm_apply _).2 (freeHomEquiv_map_comp h _)
  rw [h3]
  exact (Equiv.bijective _).comp ((AddEquiv.bijective _).comp
    (h2.comp ((AddEquiv.bijective _).comp (Equiv.bijective _))))

/-- Two sheaves with universal sections on the same open set are isomorphic. -/
private theorem exists_iso_of_bijective {W : Opens X} {A B : ModuleSheaf k X}
    {a : A.obj.obj (op W)} {b : B.obj.obj (op W)}
    (ha : ∀ K : ModuleSheaf k X, Function.Bijective fun φ : A ⟶ K => φ.hom.app (op W) a)
    (hb : ∀ K : ModuleSheaf k X, Function.Bijective fun φ : B ⟶ K => φ.hom.app (op W) b) :
    ∃ e : A ≅ B, e.hom.hom.app (op W) a = b ∧ e.inv.hom.app (op W) b = a := by
  obtain ⟨φ, hφ⟩ := (ha B).2 b
  obtain ⟨ψ, hψ⟩ := (hb A).2 a
  refine ⟨⟨φ, ψ, (ha A).1 ?_, (hb B).1 ?_⟩, hφ, hψ⟩
  · exact (congrArg (ψ.hom.app (op W)) hφ).trans hψ
  · exact (congrArg (φ.hom.app (op W)) hψ).trans hφ

section Pullback

variable (f : X ⟶ Y)

/-- The inverse image `f^* s` of a section `s` of `F` on `V`, a section of `f⁻¹ F` on `f⁻¹ V`. -/
noncomputable def pullbackSection {F : ModuleSheaf k Y} {V : Opens Y} (s : F.obj.obj (op V)) :
    ((pullback k f).obj F).obj.obj (op ((Opens.map f).obj V)) :=
  ((adj k f).unit.app F).hom.app (op V) s

/-- The inverse image of sections is natural in the sheaf. -/
theorem pullbackSection_map {F G : ModuleSheaf k Y} (φ : F ⟶ G) {V : Opens Y}
    (s : F.obj.obj (op V)) : pullbackSection f (φ.hom.app (op V) s) =
      ((pullback k f).map φ).hom.app (op ((Opens.map f).obj V)) (pullbackSection f s) :=
  ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op V)) ((adj k f).unit.naturality φ)) s

/-- The inverse image of sections is compatible with restrictions. -/
theorem pullbackSection_res {F : ModuleSheaf k Y} {V W : Opens Y} (h : V ⟶ W)
    (s : F.obj.obj (op W)) : pullbackSection f (F.obj.map h.op s) =
      ((pullback k f).obj F).obj.map ((Opens.map f).map h).op (pullbackSection f s) :=
  NatTrans.naturality_apply ((adj k f).unit.app F).hom h.op s

/-- The germ of `f^* s` at `x` corresponds to the germ of `s` at `f x`. -/
theorem germ_pullbackSection {F : ModuleSheaf k Y} {V : Opens Y} (s : F.obj.obj (op V)) (x : X)
    (hx : f x ∈ V) : ((pullback k f).obj F).presheaf.germ ((Opens.map f).obj V) x hx
      (pullbackSection f s) = (pullbackStalkIso k f x).inv.app F (F.presheaf.germ V (f x) hx s) :=
  (ConcreteCategory.congr_hom (germ_pullbackStalkIso_inv k f x F hx) s).symm

private theorem bijective_pullbackSection_freeSection (V : Opens Y) (K : ModuleSheaf k X) :
    Function.Bijective fun φ : (pullback k f).obj ((free k Y).obj V) ⟶ K =>
      φ.hom.app (op ((Opens.map f).obj V)) (pullbackSection f (freeSection k V)) := by
  refine Eq.mpr (congrArg _ (funext fun φ => ?_)) (((adj k f).homEquiv _ _).trans
    (freeHomEquiv (K := (pushforward k f).obj K)).toEquiv).bijective
  refine Eq.symm ((congrArg (fun ψ => ψ.hom.app (op V) (freeSection k V))
    ((adj k f).homEquiv_unit _ _ φ)).trans ?_)
  rfl

private theorem exists_freePullbackIso (V : Opens Y) :
    ∃ e : (pullback k f).obj ((free k Y).obj V) ≅ (free k X).obj ((Opens.map f).obj V),
      e.hom.hom.app _ (pullbackSection f (freeSection k V)) = freeSection k _ ∧
        e.inv.hom.app _ (freeSection k _) = pullbackSection f (freeSection k V) :=
  exists_iso_of_bijective (bijective_pullbackSection_freeSection f V)
    (bijective_freeSection ((Opens.map f).obj V))

variable (k) in
/-- `f⁻¹ P_V = P_{f⁻¹ V}`, naturally in `V`. -/
noncomputable def freePullbackIso : free k Y ⋙ pullback k f ≅ Opens.map f ⋙ free k X :=
  NatIso.ofComponents (fun V => (exists_freePullbackIso f V).choose) fun {V W} h => by
    refine (bijective_pullbackSection_freeSection f V _).1 ?_
    have hV := (exists_freePullbackIso (k := k) f V).choose_spec.1
    have hW := (exists_freePullbackIso (k := k) f W).choose_spec.1
    let e := (exists_freePullbackIso (k := k) f W).choose
    refine (congrArg (e.hom.hom.app _) (pullbackSection_map f ((free k Y).map h) _).symm).trans ?_
    refine (congrArg (fun s => e.hom.hom.app _ (pullbackSection f s))
      (free_map_freeSection h)).trans ?_
    refine (congrArg (e.hom.hom.app _) (pullbackSection_res f h _)).trans ?_
    refine (NatTrans.naturality_apply e.hom.hom ((Opens.map f).map h).op _).trans ?_
    refine (congrArg _ hW).trans (Eq.trans ?_ (congrArg _ hV).symm)
    exact (free_map_freeSection ((Opens.map f).map h)).symm

/-- `freePullbackIso` is compatible with the canonical sections. -/
theorem freePullbackIso_inv_app_freeSection (V : Opens Y) :
    ((freePullbackIso k f).inv.app V).hom.app _ (freeSection k _) =
      pullbackSection f (freeSection k V) :=
  (exists_freePullbackIso f V).choose_spec.2

/-- The value of `freeHomEquiv` at the inverse image of a morphism is the inverse image of the
section. -/
theorem freeHomEquiv_freePullbackIso {V : Opens Y} {K : ModuleSheaf k Y}
    (φ : (free k Y).obj V ⟶ K) :
    freeHomEquiv ((freePullbackIso k f).inv.app V ≫ (pullback k f).map φ) =
      pullbackSection f (freeHomEquiv φ) := by
  refine (freeHomEquiv_comp _ _).trans (Eq.trans ?_ (pullbackSection_map f φ _).symm)
  exact congrArg _ (freePullbackIso_inv_app_freeSection f V)

end Pullback

private theorem exists_freeTopIso :
    ∃ e : (free k X).obj ⊤ ≅ (const k X).obj (.of k k),
      e.hom.hom.app _ (freeSection k ⊤) = (constAdj k X).unit.app (.of k k) (1 : k) := by
  have h (K : ModuleSheaf k X) : Function.Bijective fun φ : (const k X).obj (.of k k) ⟶ K =>
      φ.hom.app (op ⊤) ((constAdj k X).unit.app (.of k k) (1 : k)) := by
    refine Eq.mpr (congrArg _ (funext fun φ => ?_)) ((((constAdj k X).homEquiv _ _).trans
      ModuleCat.homEquiv).trans (LinearMap.ringLmapEquivSelf k ℕ _).toEquiv).bijective
    exact congrArg (fun ψ : ModuleCat.of k k ⟶ K.obj.obj (op ⊤) => ψ (1 : k))
      ((constAdj k X).homEquiv_unit _ _ φ).symm
  obtain ⟨e, he, -⟩ := exists_iso_of_bijective (bijective_freeSection ⊤) h
  exact ⟨e, he⟩

variable (k X) in
/-- `P_X` is the constant sheaf with the value `k`. -/
noncomputable def freeTopIso : (free k X).obj ⊤ ≅ (const k X).obj (.of k k) :=
  exists_freeTopIso.choose

/-- The isomorphism `freeTopIso` corresponds to the constant section `1`. -/
theorem freeHomEquiv_freeTopIso_hom :
    freeHomEquiv (freeTopIso k X).hom = (constAdj k X).unit.app (.of k k) (1 : k) :=
  exists_freeTopIso.choose_spec

/-! ### The exact sequence for two open sets -/

theorem mono_free_map {V W : Opens X} (h : V ⟶ W) : Mono ((free k X).map h) := by
  rw [mono_iff_stalk]
  intro x
  by_cases hx : x ∈ V
  · have := isIso_stalk_free_map (k := k) h hx
    exact IsIso.mono_of_iso _
  · exact ⟨fun _ _ _ => (supportedOn_free V x hx).eq_of_tgt _ _⟩

section Two

variable (U V : Opens X)

/-- The map `P_{U ∩ V} ⟶ P_U`. -/
private noncomputable abbrev a₁ : (free k X).obj (U ⊓ V) ⟶ (free k X).obj U :=
  (free k X).map (homOfLE inf_le_left)

/-- The map `P_{U ∩ V} ⟶ P_V`. -/
private noncomputable abbrev a₂ : (free k X).obj (U ⊓ V) ⟶ (free k X).obj V :=
  (free k X).map (homOfLE inf_le_right)

/-- The map `P_U ⟶ P_{U ∪ V}`. -/
private noncomputable abbrev b₁ : (free k X).obj U ⟶ (free k X).obj (U ⊔ V) :=
  (free k X).map (homOfLE le_sup_left)

/-- The map `P_V ⟶ P_{U ∪ V}`. -/
private noncomputable abbrev b₂ : (free k X).obj V ⟶ (free k X).obj (U ⊔ V) :=
  (free k X).map (homOfLE le_sup_right)

private theorem a₁_comp_b₁ : a₁ U V ≫ b₁ U V = a₂ (k := k) U V ≫ b₂ U V := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

private theorem sheafCondition_forget (K : ModuleSheaf k X) :
    (Opens.mayerVietorisSquare U V).SheafCondition (K.obj ⋙ forget _) :=
  ((Opens.mayerVietorisSquare U V).sheafCondition_of_sheaf K).map (forget _)

/-- A morphism on `P_{U ∪ V}` is determined by its restrictions to `P_U` and `P_V`. -/
private theorem hom_ext_sup {K : ModuleSheaf k X} {φ ψ : (free k X).obj (U ⊔ V) ⟶ K}
    (h : b₁ U V ≫ φ = b₁ U V ≫ ψ) (h' : b₂ U V ≫ φ = b₂ U V ≫ ψ) : φ = ψ := by
  refine freeHomEquiv.injective ((sheafCondition_forget U V K).ext ?_ ?_)
  · have h1 := congrArg freeHomEquiv h
    rwa [freeHomEquiv_map_comp, freeHomEquiv_map_comp] at h1
  · have h1 := congrArg freeHomEquiv h'
    rwa [freeHomEquiv_map_comp, freeHomEquiv_map_comp] at h1

/-- Morphisms on `P_U` and `P_V` that agree on `P_{U ∩ V}` come from a morphism on `P_{U ∪ V}`. -/
private theorem exists_hom_sup {K : ModuleSheaf k X} (φ : (free k X).obj U ⟶ K)
    (ψ : (free k X).obj V ⟶ K) (h : a₁ U V ≫ φ = a₂ U V ≫ ψ) :
    ∃ χ : (free k X).obj (U ⊔ V) ⟶ K, b₁ U V ≫ χ = φ ∧ b₂ U V ≫ χ = ψ := by
  have h1 := congrArg freeHomEquiv h
  rw [freeHomEquiv_map_comp, freeHomEquiv_map_comp] at h1
  obtain ⟨r, hr, hr'⟩ : ∃ r : K.obj.obj (op (U ⊔ V)),
      K.obj.map (homOfLE le_sup_left : U ⟶ U ⊔ V).op r = freeHomEquiv φ ∧
        K.obj.map (homOfLE le_sup_right : V ⟶ U ⊔ V).op r = freeHomEquiv ψ :=
    ⟨(sheafCondition_forget U V K).glue _ _ h1,
      (sheafCondition_forget U V K).map_f₂₄_op_glue _ _ h1,
      (sheafCondition_forget U V K).map_f₃₄_op_glue _ _ h1⟩
  refine ⟨freeHomEquiv.symm r, freeHomEquiv.injective ?_, freeHomEquiv.injective ?_⟩
  · rw [freeHomEquiv_map_comp, AddEquiv.apply_symm_apply, hr]
  · rw [freeHomEquiv_map_comp, AddEquiv.apply_symm_apply, hr']

private theorem mono_lift : Mono (biprod.lift (a₁ (k := k) U V) (-a₂ U V)) := by
  have h : Mono (a₁ (k := k) U V) := mono_free_map _
  rw [← biprod.lift_fst (a₁ (k := k) U V) (-a₂ U V)] at h
  exact mono_of_mono _ biprod.fst

private theorem epi_desc : Epi (biprod.desc (b₁ (k := k) U V) (b₂ U V)) := by
  refine ⟨fun {K} φ ψ h => hom_ext_sup U V ?_ ?_⟩
  · rw [← biprod.inl_desc_assoc (b₁ U V) (b₂ U V) φ, h, biprod.inl_desc_assoc]
  · rw [← biprod.inr_desc_assoc (b₁ U V) (b₂ U V) φ, h, biprod.inr_desc_assoc]

private theorem exists_desc_comp_eq {K : ModuleSheaf k X}
    (φ : (free k X).obj U ⊞ (free k X).obj V ⟶ K)
    (hφ : biprod.lift (a₁ (k := k) U V) (-a₂ U V) ≫ φ = 0) :
    ∃ χ, biprod.desc (b₁ (k := k) U V) (b₂ U V) ≫ χ = φ := by
  have h : φ = biprod.desc (biprod.inl ≫ φ) (biprod.inr ≫ φ) := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp
  rw [h, biprod.lift_desc, Preadditive.neg_comp, add_neg_eq_zero] at hφ
  obtain ⟨χ, hχ, hχ'⟩ := exists_hom_sup U V _ _ hφ
  refine ⟨χ, biprod.hom_ext' _ _ ?_ ?_⟩
  · rw [biprod.inl_desc_assoc, hχ]
  · rw [biprod.inr_desc_assoc, hχ']

variable (k) in
/-- The sequence `0 → P_{U ∩ V} → P_U ⊕ P_V → P_{U ∪ V} → 0`. -/
noncomputable def freeShortComplex : ShortComplex (ModuleSheaf k X) where
  X₁ := (free k X).obj (U ⊓ V)
  X₂ := (free k X).obj U ⊞ (free k X).obj V
  X₃ := (free k X).obj (U ⊔ V)
  f := biprod.lift ((free k X).map (homOfLE inf_le_left)) (-(free k X).map (homOfLE inf_le_right))
  g := biprod.desc ((free k X).map (homOfLE le_sup_left)) ((free k X).map (homOfLE le_sup_right))
  zero := by
    rw [biprod.lift_desc, Preadditive.neg_comp, add_neg_eq_zero]
    exact a₁_comp_b₁ U V

/-- **The sequence for two open sets is exact.** The long exact sequence of its extensions is the
Mayer–Vietoris sequence of `U` and `V`. -/
theorem shortExact_freeShortComplex : (freeShortComplex k U V).ShortExact := by
  have h1 : Mono (freeShortComplex k U V).f := mono_lift U V
  have h2 : Epi (freeShortComplex k U V).g := epi_desc U V
  exact ⟨ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' _ _ fun φ hφ =>
    ⟨(exists_desc_comp_eq U V φ hφ).choose, (exists_desc_comp_eq U V φ hφ).choose_spec⟩)⟩

end Two

variable (k) in
/-- The sequence is natural for inclusions `U' ⊆ U` and `V' ⊆ V`. -/
noncomputable def freeShortComplexMap {U U' V V' : Opens X} (hU : U' ≤ U) (hV : V' ≤ V) :
    freeShortComplex k U' V' ⟶ freeShortComplex k U V where
  τ₁ := (free k X).map (homOfLE (inf_le_inf hU hV))
  τ₂ := biprod.map ((free k X).map (homOfLE hU)) ((free k X).map (homOfLE hV))
  τ₃ := (free k X).map (homOfLE (sup_le_sup hU hV))
  comm₁₂ := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [freeShortComplex, ← Functor.map_comp]
  comm₂₃ := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [freeShortComplex, ← Functor.map_comp]

/-! ### Local vanishing -/

/-- **A class of positive degree is zero near each point.** -/
theorem exists_free_map_comp_eq_zero {V : Opens X} {x : X} (hx : x ∈ V) {K : ModuleSheaf k X}
    {n : ℕ} (hn : n ≠ 0) (a : Ext.{u} ((free k X).obj V) K n) :
    ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧
      (Ext.mk₀ ((free k X).map (homOfLE h))).comp a (zero_add n) = 0 := by
  let Q (W : {W : Opens X // W ≤ V ∧ x ∈ W}) : ModuleSheaf k X := (free k X).obj W
  obtain ⟨W, hW⟩ := Ext.exists_mk₀_comp_eq_zero (Q := Q)
    (fun W => (free k X).map (homOfLE W.2.1)) (fun I K g _ φ => by
      have hg : TopCat.Presheaf.IsLocallySurjective g.hom :=
        (TopCat.Sheaf.isLocallySurjective_iff_epi g).2 inferInstance
      obtain ⟨W, hW, ⟨t, ht⟩, hxW⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 hg V
        (freeHomEquiv φ) x hx
      refine ⟨⟨W, hW, hxW⟩, freeHomEquiv.symm t, freeHomEquiv.injective ?_⟩
      rw [freeHomEquiv_comp, freeHomEquiv_map_comp, AddEquiv.apply_symm_apply, ht]
      rfl) hn a
  exact ⟨W, W.2.1, W.2.2, hW⟩

/-- The inclusion of an open subset. -/
abbrev openIncl (V : Opens X) : TopCat.of V ⟶ X := V.inclusion'

theorem isOpenEmbedding_openIncl (V : Opens X) : IsOpenEmbedding (openIncl V) :=
  V.isOpenEmbedding

theorem range_openIncl (V : Opens X) : Set.range (openIncl V) = V := Subtype.range_val

/-- The restriction to the open subset `W` and the composition with `P_W ⟶ P_V`. -/
theorem extPullback_openIncl_eq_zero_iff {V W : Opens X} (h : W ≤ V) {K : ModuleSheaf k X} {n : ℕ}
    (a : Ext.{u} ((free k X).obj V) K n) : extPullback (openIncl W) a = 0 ↔
      (Ext.mk₀ ((free k X).map (homOfLE h))).comp a (zero_add n) = 0 := by
  have h1 : IsIso ((pullback k (openIncl W)).map ((free k X).map (homOfLE h))) := by
    rw [isIso_iff_stalk]
    exact fun x => (isIso_stalk_pullback_map_iff (openIncl W) x _).2 (isIso_stalk_free_map _ x.2)
  refine extPullback_eq_zero_iff_of_isOpenEmbedding (isOpenEmbedding_openIncl W) ?_ _ a
  rw [range_openIncl]
  exact supportedOn_free W

/-! ### The cohomology of an open subset -/

/-- The restriction of `P_V` to `V` is the constant sheaf `k`. -/
theorem nonempty_pullback_free_iso (V : Opens X) :
    Nonempty ((pullback k (openIncl V)).obj ((free k X).obj V) ≅
      (const k (TopCat.of V)).obj (.of k k)) := by
  have h : (Opens.map (openIncl V)).obj V = ⊤ := Opens.ext (Set.eq_univ_of_forall fun x => x.2)
  exact ⟨(freePullbackIso k (openIncl V)).app V ≪≫ eqToIso (congrArg (free k _).obj h) ≪≫
    freeTopIso k _⟩

section Cohomology

variable (V : Opens X) (K : ModuleSheaf k X) (n : ℕ)

theorem bijective_extPullback_openIncl_free :
    Function.Bijective (extPullback (openIncl V) : Ext.{u} ((free k X).obj V) K n → _) :=
  bijective_extPullback_of_isOpenEmbedding (isOpenEmbedding_openIncl V)
    (by rw [range_openIncl]; exact supportedOn_free V) K n

private theorem nonempty_equiv_of_bijective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (h : Function.Bijective f) : Nonempty (A ≃+ B) := ⟨AddEquiv.ofBijective f h⟩

private theorem nonempty_ext_free_equiv_ext_pullback :
    Nonempty (Ext.{u} ((free k X).obj V) K n ≃+
      Ext.{u} ((pullback k (openIncl V)).obj ((free k X).obj V))
        ((pullback k (openIncl V)).obj K) n) :=
  nonempty_equiv_of_bijective _ (bijective_extPullback_openIncl_free V K n)

private theorem nonempty_ext_pullback_free_equiv :
    Nonempty (Ext.{u} ((pullback k (openIncl V)).obj ((free k X).obj V))
      ((pullback k (openIncl V)).obj K) n ≃+
        Ext.{u} ((const k (TopCat.of V)).obj (.of k k)) ((pullback k (openIncl V)).obj K) n) :=
  ⟨Ext.congrIso (nonempty_pullback_free_iso V).some (Iso.refl _)⟩

/-- **`Extⁿ(P_V, K)` is the cohomology of `V`**, that is, `Extⁿ(k, K|_V)` for the constant sheaf `k`
on `V`. -/
theorem nonempty_ext_free_equiv :
    Nonempty (Ext.{u} ((free k X).obj V) K n ≃+
      Ext.{u} ((const k (TopCat.of V)).obj (.of k k)) ((pullback k (openIncl V)).obj K) n) := by
  obtain ⟨e⟩ := nonempty_ext_free_equiv_ext_pullback V K n
  obtain ⟨e'⟩ := nonempty_ext_pullback_free_equiv V K n
  exact ⟨e.trans e'⟩

end Cohomology

/-! ### The Mayer–Vietoris sequence -/

section MayerVietoris

private theorem eq_zero_of_biprod {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] {A B K : C}
    {n : ℕ} (a : Ext.{u} (A ⊞ B) K n) (hA : (Ext.mk₀ biprod.inl).comp a (zero_add n) = 0)
    (hB : (Ext.mk₀ biprod.inr).comp a (zero_add n) = 0) : a = 0 := by
  rw [← Ext.mk₀_id_comp a, ← biprod.total, Ext.mk₀_add, Ext.add_comp, ← Ext.mk₀_comp_mk₀_assoc,
    ← Ext.mk₀_comp_mk₀_assoc, hA, hB, Ext.comp_zero, Ext.comp_zero, add_zero]

variable (U V : Opens X) (K : ModuleSheaf k X)

/-- **Mayer–Vietoris.** A class on `U ∪ V` that is zero on `U` and on `V` comes from a class on
`U ∩ V` of degree one less. -/
theorem exists_extClass_comp_eq {n m : ℕ} (hn : 1 + m = n)
    (a : Ext.{u} ((free k X).obj (U ⊔ V)) K n)
    (hU : (Ext.mk₀ ((free k X).map (homOfLE le_sup_left : U ⟶ U ⊔ V))).comp a (zero_add n) = 0)
    (hV : (Ext.mk₀ ((free k X).map (homOfLE le_sup_right : V ⟶ U ⊔ V))).comp a (zero_add n) = 0) :
    ∃ b : Ext.{u} ((free k X).obj (U ⊓ V)) K m,
      (shortExact_freeShortComplex U V).extClass.comp b hn = a := by
  refine Ext.contravariant_sequence_exact₃ (shortExact_freeShortComplex U V) K a ?_ hn
  refine eq_zero_of_biprod _ ?_ ?_
  · refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans (Eq.trans ?_ hU)
    exact congrArg (fun φ => (Ext.mk₀ φ).comp a (zero_add n)) (biprod.inl_desc _ _)
  · refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans (Eq.trans ?_ hV)
    exact congrArg (fun φ => (Ext.mk₀ φ).comp a (zero_add n)) (biprod.inr_desc _ _)

/-- If `U` and `V` have no cohomology in the degrees `n` and `n + 1`, then the connecting map
`Hⁿ(U ∩ V) → Hⁿ⁺¹(U ∪ V)` is bijective. -/
theorem bijective_extClass_comp (n : ℕ)
    (hU : ∀ a : Ext.{u} ((free k X).obj U) K n, a = 0)
    (hV : ∀ a : Ext.{u} ((free k X).obj V) K n, a = 0)
    (hU' : ∀ a : Ext.{u} ((free k X).obj U) K (n + 1), a = 0)
    (hV' : ∀ a : Ext.{u} ((free k X).obj V) K (n + 1), a = 0) :
    Function.Bijective fun b : Ext.{u} ((free k X).obj (U ⊓ V)) K n =>
      (shortExact_freeShortComplex U V).extClass.comp b (Nat.add_comm 1 n) := by
  refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.mk' (fun b : Ext.{u} _ K n =>
    (shortExact_freeShortComplex U V).extClass.comp b (Nat.add_comm 1 n)) fun b b' =>
      Ext.comp_add _ _ _ _)).2 fun b hb => ?_, fun a => ?_⟩
  · obtain ⟨c, rfl⟩ := Ext.contravariant_sequence_exact₁ (shortExact_freeShortComplex U V) K b
      (Nat.add_comm 1 n) hb
    have hc : c = 0 := eq_zero_of_biprod c (hU _) (hV _)
    rw [hc, Ext.comp_zero]
  · exact exists_extClass_comp_eq U V K _ a (hU' _) (hV' _)

/-- **Mayer–Vietoris for `X = U ∪ V`**, in terms of the cohomology of the spaces `U`, `V`, `U ∩ V`
and `X`. If `U` and `V` have no cohomology in the degrees `n` and `n + 1` with coefficients in `K`,
then `Hⁿ(U ∩ V; K) ≅ Hⁿ⁺¹(X; K)`. -/
theorem nonempty_mayerVietoris_equiv (hUV : U ⊔ V = ⊤) (n : ℕ)
    (h : ∀ W ∈ ({U, V} : Set (Opens X)), ∀ m ∈ ({n, n + 1} : Set ℕ),
      ∀ a : Ext.{u} ((const k (TopCat.of W)).obj (.of k k)) ((pullback k (openIncl W)).obj K) m,
        a = 0) :
    Nonempty (Ext.{u} ((const k (TopCat.of (U ⊓ V : Opens X))).obj (.of k k))
        ((pullback k (openIncl (U ⊓ V))).obj K) n ≃+
      Ext.{u} ((const k X).obj (.of k k)) K (n + 1)) := by
  have h1 {W : Opens X} (hW : W ∈ ({U, V} : Set (Opens X))) {m : ℕ} (hm : m ∈ ({n, n + 1} : Set ℕ))
      (a : Ext.{u} ((free k X).obj W) K m) : a = 0 := by
    obtain ⟨e⟩ := nonempty_ext_free_equiv W K m
    exact e.injective ((h W hW m hm _).trans (h W hW m hm _).symm)
  have h2 := bijective_extClass_comp U V K n (h1 (.inl rfl) (.inl rfl)) (h1 (.inr rfl) (.inl rfl))
    (h1 (.inl rfl) (.inr rfl)) (h1 (.inr rfl) (.inr rfl))
  obtain ⟨e₁⟩ := nonempty_ext_free_equiv (U ⊓ V) K n
  obtain ⟨e₂⟩ := nonempty_equiv_of_bijective (AddMonoidHom.mk'
    (fun b : Ext.{u} ((free k X).obj (U ⊓ V)) K n =>
      (shortExact_freeShortComplex U V).extClass.comp b (Nat.add_comm 1 n))
        fun _ _ => Ext.comp_add ..) h2
  have e₃ : (free k X).obj (U ⊔ V) ≅ (const k X).obj (.of k k) :=
    eqToIso (congrArg _ hUV) ≪≫ freeTopIso k X
  exact ⟨e₁.symm.trans (e₂.trans (Ext.congrIso e₃ (Iso.refl K)))⟩

end MayerVietoris

end Free

end ModuleSheaf
