/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.OpenRestriction
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UnitInterval

/-!
# Homotopy invariance of the extensions of sheaves

Let `E` be a topological space and `q : E × [0, 1] ⟶ E` the projection. For all sheaves `F` and `G`
of `k`-modules on `E` the inverse image `Extⁿ(F, G) → Extⁿ(q⁻¹ F, q⁻¹ G)` is bijective. There is no
hypothesis on `E`, `F` or `G`. For the constant sheaf `F = k` this is the homotopy invariance of
cohomology. It is necessary that the sheaves on `E × [0, 1]` are inverse images: the sheaf on
`[0, 1]` that is `k` on `(0, 1)` and zero at the end points has `H¹ = k`, see
`ModuleSheaf.Interval.nonempty_ext_openInterval_equiv` in
`Geomlib/Sheaves/HomotopyInvarianceExamples.lean`.

## Main definitions

* `ModuleSheaf.cylProj E`, `ModuleSheaf.cylIncl E t`: the projection `E × [0, 1] ⟶ E` and the
  inclusion of `E × {t}`.

## Main results

* `ModuleSheaf.exists_map_eq_map_pullbackSection`: a section of `f⁻¹ G` is locally the inverse image
  of a section of `G`.
* `ModuleSheaf.bijective_extPullback_cylProj`: homotopy invariance.
* `ModuleSheaf.extPullback_cylIncl_comp_eq_zero_iff`: the homotopy lemma for one class.
* `ModuleSheaf.bijective_extPullback_of_homotopy`: the inverse image under a homotopy equivalence of
  a special form, for coefficients that need not be constant.
* `ModuleSheaf.extConstPullback_eq_of_homotopic`: homotopic maps induce the same map on the
  extensions of constant sheaves. `ModuleSheaf.bijective_extConstPullback_of_homotopyEquiv`: a
  homotopy equivalence induces an isomorphism.
* `ModuleSheaf.ext_const_eq_zero_of_contractibleSpace`: a contractible space has no cohomology in
  positive degrees with constant coefficients.
* `ModuleSheaf.nonempty_mayerVietoris_equiv_of_contractibleSpace`: if `X` is the union of two
  contractible open subsets `U` and `V`, then `Hⁿ(U ∩ V; M) ≅ Hⁿ⁺¹(X; M)` for `n > 0`.

## The proof

The inverse image is injective, because `q` has a section. It is surjective for `n = 0`: a morphism
`q⁻¹ F ⟶ q⁻¹ G` that is zero on `E × {0}` is zero, because a section of `q⁻¹ G` over `V × [0, 1]`
has the same germs, up to the canonical isomorphisms, at all points of `{x} × [0, 1]`.

Let `n > 0`, and let `α` be a class on the free sheaf `P_{V × [0, 1]}` with values in `q⁻¹ G`. Near
each point of `{x} × [0, 1]` it is zero. If it is zero near `{x} × [0, c]` and near `{x} × [c, d]`,
then the sequence of two open sets gives a class of degree `n - 1` near `(x, c)`. On a small product
`V' × J` this class is zero, or for `n = 1` the inverse image of a section of `G`. In both cases it
extends to `V' × [0, 1]`, so `α` is zero near `{x} × [0, d]`. By compactness `α` is zero on
`V' × [0, 1]` for a neighborhood `V'` of `x`.

So for each class `α` on `q⁻¹ F` there is an epimorphism `F' ⟶ F` such that `α` is zero on `q⁻¹ F'`:
take for `F'` a sum of free sheaves. The long exact sequence for the kernel reduces the degree.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian
open scoped ContinuousMap

universe u

/-! ### Two lemmas on extension classes -/

section Classes

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] {K : C} {n : ℕ}

private theorem mk₀_desc_comp_eq_zero {A B Z : C} (f : A ⟶ Z) (g : B ⟶ Z) (a : Ext.{u} Z K n)
    (hf : (Ext.mk₀ f).comp a (zero_add n) = 0) (hg : (Ext.mk₀ g).comp a (zero_add n) = 0) :
    (Ext.mk₀ (biprod.desc f g)).comp a (zero_add n) = 0 := by
  rw [biprod.desc_eq, Ext.mk₀_add, Ext.add_comp, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero, hf, hg, Ext.comp_zero,
    Ext.comp_zero, add_zero]

/-- Let `φ : S' ⟶ S` be a morphism of short exact sequences. If the restriction of the class `β`
to `S'.X₁` comes from a class on `S'.X₂`, then the restriction of the class `δ β` to `S'.X₃` is
zero. -/
private theorem mk₀_τ₃_comp_eq_zero {S S' : ShortComplex C} (hS : S.ShortExact)
    (hS' : S'.ShortExact) (φ : S' ⟶ S) {m : ℕ} (hn : 1 + m = n) (β : Ext.{u} S.X₁ K m)
    (γ : Ext.{u} S'.X₂ K m)
    (h : (Ext.mk₀ S'.f).comp γ (zero_add m) = (Ext.mk₀ φ.τ₁).comp β (zero_add m)) :
    (Ext.mk₀ φ.τ₃).comp (hS.extClass.comp β hn) (zero_add n) = 0 := by
  rw [← Ext.comp_assoc _ _ _ (zero_add 1) hn (by lia), ← hS'.extClass_naturality hS φ,
    Ext.comp_assoc _ _ _ (add_zero 1) (zero_add m) (by lia), ← h, hS'.extClass_comp_assoc]

end Classes

namespace ModuleSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}

/-! ### The restriction of classes on `P_V` -/

section Restriction

variable {K : ModuleSheaf k X} {n : ℕ}

/-- The restriction of a class on `P_V` to `P_W`, for `W ⊆ V`. -/
private noncomputable def res {V W : Opens X} (h : W ≤ V) (α : Ext.{u} ((free k X).obj V) K n) :
    Ext.{u} ((free k X).obj W) K n :=
  (Ext.mk₀ ((free k X).map (homOfLE h))).comp α (zero_add n)

private theorem res_res {U V W : Opens X} (h : W ≤ V) (h' : V ≤ U)
    (α : Ext.{u} ((free k X).obj U) K n) : res h (res h' α) = res (h.trans h') α := by
  rw [res, res, res, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp]
  rfl

private theorem res_zero {V W : Opens X} (h : W ≤ V) :
    res h (0 : Ext.{u} ((free k X).obj V) K n) = 0 := Ext.comp_zero ..

private theorem res_eq_zero {U V W : Opens X} (h : W ≤ V) (h' : V ≤ U)
    {α : Ext.{u} ((free k X).obj U) K n} (hα : res h' α = 0) : res (h.trans h') α = 0 := by
  rw [← res_res h h', hα, res_zero]

private theorem res_mk₀ {V W : Opens X} (h : W ≤ V) (φ : (free k X).obj V ⟶ K) :
    res h (Ext.mk₀ φ) = Ext.mk₀ ((free k X).map (homOfLE h) ≫ φ) := Ext.mk₀_comp_mk₀ _ _

/-- **Two open sets.** Let `α` be a class on `T` that is zero on `U₁` and on `U₂`. It gives a class
`β` on `U₁ ∩ U₂`, of degree one less. Let `U₁' ⊆ U₁` and `U₂' ⊆ U₂`. If the restriction of `β` to
`U₁' ∩ U₂'` comes from a class on `U₁'`, then `α` is zero on `U₁' ∪ U₂'`. -/
private theorem exists_class_inf {T U₁ U₂ : Opens X} (h₁ : U₁ ≤ T) (h₂ : U₂ ≤ T) {m : ℕ}
    (hn : 1 + m = n) (α : Ext.{u} ((free k X).obj T) K n) (hα₁ : res h₁ α = 0)
    (hα₂ : res h₂ α = 0) : ∃ β : Ext.{u} ((free k X).obj (U₁ ⊓ U₂)) K m,
      ∀ {U₁' U₂' : Opens X} (k₁ : U₁' ≤ U₁) (k₂ : U₂' ≤ U₂) (γ : Ext.{u} ((free k X).obj U₁') K m),
        res inf_le_left γ = res (inf_le_inf k₁ k₂) β →
          res (sup_le (k₁.trans h₁) (k₂.trans h₂)) α = 0 := by
  have hS := shortExact_freeShortComplex (k := k) U₁ U₂
  let α₀ := res (sup_le h₁ h₂) α
  have h0 : (Ext.mk₀ (freeShortComplex k U₁ U₂).g).comp α₀ (zero_add n) = 0 :=
    mk₀_desc_comp_eq_zero _ _ _ ((res_res le_sup_left (sup_le h₁ h₂) α).trans hα₁)
      ((res_res le_sup_right (sup_le h₁ h₂) α).trans hα₂)
  obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hS K α₀ h0 hn
  refine ⟨β, fun {U₁' U₂'} k₁ k₂ γ hγ => ?_⟩
  have h1 := mk₀_τ₃_comp_eq_zero hS (shortExact_freeShortComplex U₁' U₂')
    (freeShortComplexMap k k₁ k₂) hn β ((Ext.mk₀ biprod.fst).comp γ (zero_add m)) (by
      refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans (Eq.trans ?_ hγ)
      exact congrArg (fun φ => (Ext.mk₀ φ).comp γ (zero_add m)) (biprod.lift_fst _ _))
  rw [hβ] at h1
  exact (res_res _ _ α).symm.trans h1

end Restriction

/-! ### Sections of an inverse image -/

private theorem map_map (K : ModuleSheaf k X) {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W)
    (s : K.obj.obj (op W)) : K.obj.map (homOfLE h).op (K.obj.map (homOfLE h').op s) =
      K.obj.map (homOfLE (h.trans h')).op s := by
  rw [← ConcreteCategory.comp_apply, ← K.obj.map_comp]
  rfl

/-- A section of `f⁻¹ G` is, near each point `x`, the inverse image of a section of `G`. -/
theorem exists_map_eq_map_pullbackSection (f : X ⟶ Y) {G : ModuleSheaf k Y} {U : Opens X} {x : X}
    (hx : x ∈ U) (s : ((pullback k f).obj G).obj.obj (op U)) :
    ∃ (V : Opens Y) (g : G.obj.obj (op V)) (W : Opens X) (h : W ≤ U) (h' : W ≤ (Opens.map f).obj V),
      x ∈ W ∧ ((pullback k f).obj G).obj.map (homOfLE h).op s =
        ((pullback k f).obj G).obj.map (homOfLE h').op (pullbackSection f g) := by
  have h0 := (ConcreteCategory.isIso_iff_bijective ((pullbackStalkIso k f x).inv.app G)).1
    inferInstance
  obtain ⟨t, ht⟩ := h0.2 (((pullback k f).obj G).presheaf.germ U x hx s)
  obtain ⟨V, hV, g, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.presheaf t
  obtain ⟨W, hW, iU, iV, h⟩ := TopCat.Presheaf.germ_eq ((pullback k f).obj G).presheaf x hx
    (V := (Opens.map f).obj V) hV s (pullbackSection f g)
    (ht.symm.trans (germ_pullbackSection f g x hV).symm)
  exact ⟨V, g, W, iU.le, iV.le, hW, h⟩

/-! ### The cylinder -/

section Cylinder

variable {E : TopCat.{u}}

variable (E) in
/-- The projection `E × [0, 1] ⟶ E`. -/
def cylProj : TopCat.of (E × TopCat.I.{u}) ⟶ E :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

variable (E) in
/-- The inclusion of `E × {t}`. -/
def cylIncl (t : unitInterval) : E ⟶ TopCat.of (E × TopCat.I.{u}) :=
  TopCat.ofHom ⟨fun x => (x, TopCat.I.homeomorph.symm t), by fun_prop⟩

/-- The open subset `V × J` of the cylinder. -/
private def box (V : Opens E) (J : Opens unitInterval) : Opens (TopCat.of (E × TopCat.I.{u})) :=
  ⟨{p | p.1 ∈ V ∧ TopCat.I.homeomorph p.2 ∈ J}, (V.isOpen.preimage continuous_fst).inter
    (J.isOpen.preimage (TopCat.I.homeomorph.continuous.comp continuous_snd))⟩

private theorem box_mono {V V' : Opens E} {J J' : Opens unitInterval} (h : V ≤ V') (h' : J ≤ J') :
    box V J ≤ box V' J' := fun _ hp => ⟨h hp.1, h' hp.2⟩

private theorem exists_box_le {U : Opens (TopCat.of (E × TopCat.I.{u}))} {x : E} {t : unitInterval}
    (h : cylIncl E t x ∈ U) :
    ∃ (V : Opens E) (J : Opens unitInterval), x ∈ V ∧ t ∈ J ∧ box V J ≤ U := by
  obtain ⟨A, B, hA, hB, hx, ht, hAB⟩ := isOpen_prod_iff.1 U.isOpen x (TopCat.I.homeomorph.symm t) h
  refine ⟨⟨A, hA⟩, ⟨_, hB.preimage TopCat.I.homeomorph.symm.continuous⟩, hx, ht, fun p hp => ?_⟩
  exact hAB ⟨hp.1, by simpa using hp.2⟩

variable {G : ModuleSheaf k E}

/-- Every class on an open subset of the cylinder agrees on a small box `V × J` with a class on
`V × [0, 1]`. -/
private theorem exists_res_eq {U : Opens (TopCat.of (E × TopCat.I.{u}))} {x : E} {t : unitInterval}
    (h : cylIncl E t x ∈ U) {m : ℕ}
    (β : Ext.{u} ((free k _).obj U) ((pullback k (cylProj E)).obj G) m) :
    ∃ (V : Opens E) (J : Opens unitInterval) (hU : box V J ≤ U)
      (γ : Ext.{u} ((free k _).obj (box V ⊤)) ((pullback k (cylProj E)).obj G) m),
      x ∈ V ∧ t ∈ J ∧ res (box_mono le_rfl le_top) γ = res hU β := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
    obtain ⟨V, g, W, h1, h2, hW, h3⟩ :=
      exists_map_eq_map_pullbackSection (cylProj E) h (freeHomEquiv φ)
    obtain ⟨V', J, hx, ht, h4⟩ := exists_box_le hW
    have h5 : V' ⊓ V ≤ V' := inf_le_left
    have h6 : box (V' ⊓ V) ⊤ ≤ (Opens.map (cylProj E)).obj V := fun p hp => hp.1.2
    refine ⟨V' ⊓ V, J, (box_mono h5 le_rfl).trans (h4.trans h1),
      Ext.mk₀ ((free k _).map (homOfLE h6) ≫ freeHomEquiv.symm (pullbackSection (cylProj E) g)),
      ⟨hx, h2 hW⟩, ht, ?_⟩
    rw [res_mk₀, res_mk₀]
    refine congrArg _ (freeHomEquiv.injective ?_)
    rw [freeHomEquiv_map_comp, freeHomEquiv_map_comp, freeHomEquiv_map_comp,
      AddEquiv.apply_symm_apply, map_map]
    have h7 := congrArg (((pullback k (cylProj E)).obj G).obj.map
      (homOfLE ((box_mono h5 le_rfl).trans h4)).op) h3
    rw [map_map, map_map] at h7
    exact h7.symm
  · obtain ⟨W, h1, hW, h2⟩ := exists_free_map_comp_eq_zero h hm.ne' β
    obtain ⟨V, J, hx, ht, h4⟩ := exists_box_le hW
    exact ⟨V, J, h4.trans h1, 0, hx, ht, (res_zero _).trans (res_eq_zero h4 h1 h2).symm⟩

/-- **The vanishing along the interval.** A class of positive degree on `V × [0, 1]` is zero on
`V' × [0, 1]` for a neighborhood `V'` of each point of `V`. -/
private theorem exists_res_box_eq_zero {V : Opens E} {x : E} (hx : x ∈ V) {n : ℕ} (hn : n ≠ 0)
    (α : Ext.{u} ((free k _).obj (box V ⊤)) ((pullback k (cylProj E)).obj G) n) :
    ∃ (V' : Opens E) (h : V' ≤ V), x ∈ V' ∧ res (box_mono h le_rfl) α = 0 := by
  -- a subset of the interval is good if `α` is zero near `{x}` times this subset
  let good (S : Set unitInterval) : Prop := ∃ (V' : Opens E) (J : Opens unitInterval) (h : V' ≤ V),
    x ∈ V' ∧ S ⊆ J ∧ res (box_mono h (le_top : J ≤ ⊤)) α = 0
  -- near each point
  have h1 (t : unitInterval) : ∃ J : Opens unitInterval, t ∈ J ∧ good J := by
    obtain ⟨W, h1, hW, h2⟩ := exists_free_map_comp_eq_zero (x := cylIncl E t x) (V := box V ⊤)
      ⟨hx, trivial⟩ hn α
    obtain ⟨V', J, hx', ht, h4⟩ := exists_box_le hW
    refine ⟨J, ht, V' ⊓ V, J, inf_le_right, ⟨hx', hx⟩, subset_rfl, ?_⟩
    exact res_eq_zero ((box_mono inf_le_left le_rfl).trans h4) h1 h2
  -- two intervals with a common end point
  have h2 {c d : unitInterval} (hc : good (Set.Icc 0 c)) (hd : good (Set.Icc c d)) (hcd : c ≤ d) :
      good (Set.Icc 0 d) := by
    obtain ⟨V₁, J₁, h₁, hx₁, hJ₁, hα₁⟩ := hc
    obtain ⟨V₂, J₂, h₂, hx₂, hJ₂, hα₂⟩ := hd
    obtain ⟨m, hm⟩ : ∃ m, 1 + m = n := ⟨n - 1, by lia⟩
    have hc₁ : c ∈ J₁ := hJ₁ ⟨c.2.1, le_rfl⟩
    have hc₂ : c ∈ J₂ := hJ₂ ⟨le_rfl, hcd⟩
    obtain ⟨β, hβ⟩ := exists_class_inf (U₁ := box (V₁ ⊓ V₂) J₁) (U₂ := box (V₁ ⊓ V₂) J₂)
      (box_mono (inf_le_left.trans h₁) le_top) (box_mono (inf_le_left.trans h₁) le_top) hm α
      (res_eq_zero (box_mono inf_le_left le_rfl) _ hα₁)
      (res_eq_zero (box_mono inf_le_right le_rfl) _ hα₂)
    have hcU : cylIncl E c x ∈ box (V₁ ⊓ V₂) J₁ ⊓ box (V₁ ⊓ V₂) J₂ :=
      ⟨⟨⟨hx₁, hx₂⟩, hc₁⟩, ⟨⟨hx₁, hx₂⟩, hc₂⟩⟩
    obtain ⟨V₀, J₀, hU, γ, hx₀, hc₀, hγ⟩ := exists_res_eq hcU β
    let J₁' : Opens unitInterval := J₁ ⊓ (⟨Set.Iio c, isOpen_Iio⟩ ⊔ J₀)
    let J₂' : Opens unitInterval := J₂ ⊓ (⟨Set.Ioi c, isOpen_Ioi⟩ ⊔ J₀)
    let V' := V₀ ⊓ (V₁ ⊓ V₂)
    have k₁ : box V' J₁' ≤ box (V₁ ⊓ V₂) J₁ := box_mono inf_le_right inf_le_left
    have k₂ : box V' J₂' ≤ box (V₁ ⊓ V₂) J₂ := box_mono inf_le_right inf_le_left
    have h3 : box V' J₁' ⊓ box V' J₂' ≤ box V₀ J₀ := by
      rintro p ⟨⟨hp, -, h4⟩, ⟨-, -, h5⟩⟩
      refine ⟨hp.1, ?_⟩
      rcases h4 with h4 | h4
      · rcases h5 with h5 | h5
        · exact (lt_asymm (show TopCat.I.homeomorph p.2 < c from h4) h5).elim
        · exact h5
      · exact h4
    have h4 := hβ k₁ k₂ (res (box_mono inf_le_left le_top) γ) (by
      have h5 := congrArg (res h3) hγ
      rw [res_res, res_res] at h5
      rw [res_res]
      exact h5)
    refine ⟨V', J₁' ⊔ J₂', inf_le_right.trans (inf_le_left.trans h₁), ⟨hx₀, hx₁, hx₂⟩, ?_, ?_⟩
    · rintro s ⟨hs0, hs⟩
      rcases lt_trichotomy s c with h5 | rfl | h5
      · exact Or.inl ⟨hJ₁ ⟨hs0, h5.le⟩, Or.inl h5⟩
      · exact Or.inl ⟨hc₁, Or.inr hc₀⟩
      · exact Or.inr ⟨hJ₂ ⟨h5.le, hs⟩, Or.inl h5⟩
    · refine res_eq_zero ?_ _ h4
      rintro p ⟨hp, h5 | h5⟩
      · exact Or.inl ⟨hp, h5⟩
      · exact Or.inr ⟨hp, h5⟩
  choose J hJ hJ' using h1
  obtain ⟨t, ht0, ht, ⟨N, hN⟩, htJ⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun t => (J t : Set unitInterval)) (fun t => (J t).isOpen)
    (fun s _ => Set.mem_iUnion.2 ⟨s, hJ s⟩)
  have h3 (m : ℕ) : good (Set.Icc 0 (t m)) := by
    induction m with
    | zero =>
      obtain ⟨V', J', h, hx', hJ0, h4⟩ := hJ' 0
      refine ⟨V', J', h, hx', fun s hs => ?_, h4⟩
      rw [ht0, Set.Icc_self] at hs
      exact hs ▸ hJ0 (hJ 0)
    | succ m ih =>
      obtain ⟨i, hi⟩ := htJ m
      obtain ⟨V', J', h, hx', hJ0, h4⟩ := hJ' i
      exact h2 ih ⟨V', J', h, hx', hi.trans hJ0, h4⟩ (ht m.le_succ)
  obtain ⟨V', J', h, hx', hJ0, h4⟩ := h3 N
  refine ⟨V', h, hx', res_eq_zero (box_mono le_rfl fun s _ => hJ0 ⟨s.2.1, ?_⟩) _ h4⟩
  rw [hN N le_rfl]
  exact s.2.2

private theorem exists_res_preimage_eq_zero {V : Opens E} {x : E} (hx : x ∈ V) {n : ℕ} (hn : n ≠ 0)
    (α : Ext.{u} ((free k _).obj ((Opens.map (cylProj E)).obj V))
      ((pullback k (cylProj E)).obj G) n) :
    ∃ (V' : Opens E) (h : V' ≤ V), x ∈ V' ∧
      res (((Opens.map (cylProj E)).map (homOfLE h)).le) α = 0 := by
  have h1 : box V ⊤ ≤ (Opens.map (cylProj E)).obj V := fun _ hp => hp.1
  obtain ⟨V', h, hx', h2⟩ := exists_res_box_eq_zero hx hn (res h1 α)
  rw [res_res] at h2
  have h3 : (Opens.map (cylProj E)).obj V' ≤ box V' ⊤ := fun _ hp => ⟨hp, trivial⟩
  exact ⟨V', h, hx', res_eq_zero h3 _ h2⟩

/-- The germs of a section of `q⁻¹ G` along the interval: if one is zero, then all are zero. -/
private theorem germ_eq_zero {V : Opens E} {x : E} (hx : x ∈ V)
    (u : ((pullback k (cylProj E)).obj G).obj.obj (op ((Opens.map (cylProj E)).obj V)))
    {s : unitInterval} (hs : ((pullback k (cylProj E)).obj G).presheaf.germ
      ((Opens.map (cylProj E)).obj V) (cylIncl E s x) hx u = 0) (t : unitInterval) :
    ((pullback k (cylProj E)).obj G).presheaf.germ
      ((Opens.map (cylProj E)).obj V) (cylIncl E t x) hx u = 0 := by
  let P (t : unitInterval) : Prop := ((pullback k (cylProj E)).obj G).presheaf.germ
      ((Opens.map (cylProj E)).obj V) (cylIncl E t x) hx u = 0
  have hP : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).2 fun r => ?_
    obtain ⟨V', g, W, h, h', hW, hu⟩ := exists_map_eq_map_pullbackSection (cylProj E)
      (x := cylIncl E r x) (U := (Opens.map (cylProj E)).obj V) hx u
    have h1 (t : unitInterval) (ht : cylIncl E t x ∈ W) :
        P t ↔ G.presheaf.germ V' x (h' hW) g = 0 := by
      have h2 := TopCat.Presheaf.germ_res_apply ((pullback k (cylProj E)).obj G).presheaf
        (homOfLE h) (cylIncl E t x) ht u
      have h3 := TopCat.Presheaf.germ_res_apply ((pullback k (cylProj E)).obj G).presheaf
        (homOfLE h') (cylIncl E t x) ht (pullbackSection (cylProj E) g)
      have h4 := germ_pullbackSection (cylProj E) g (cylIncl E t x) (h' ht)
      have h5 := (ConcreteCategory.isIso_iff_bijective
        ((pullbackStalkIso k (cylProj E) (cylIncl E t x)).inv.app G)).1 inferInstance
      have h6 := h2.symm.trans ((congrArg _ hu).trans (h3.trans h4))
      refine (Eq.congr_left h6).trans ?_
      exact map_eq_zero_iff _ h5.1
    have h2 : Continuous fun t : unitInterval => cylIncl E t x :=
      Continuous.prodMk continuous_const TopCat.I.homeomorph.symm.continuous
    filter_upwards [h2.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds hW)] with t ht
    exact propext ((h1 t ht).trans (h1 r hW).symm)
  exact (hP.apply_eq_of_preconnectedSpace s t).mp hs

/-- A morphism between inverse images on the cylinder is zero if it is zero on `E × {0}`. -/
private theorem eq_zero_of_map_cylIncl_eq_zero {F : ModuleSheaf k E}
    (d : (pullback k (cylProj E)).obj F ⟶ (pullback k (cylProj E)).obj G)
    (hd : (pullback k (cylIncl E 0)).map d = 0) : d = 0 := by
  refine hom_ext_stalk fun p => ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, cylIncl E t x = p :=
    ⟨p.1, TopCat.I.homeomorph p.2, Prod.ext rfl (by simp [cylIncl])⟩
  rw [Functor.map_zero]
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  have h0 := (ConcreteCategory.isIso_iff_bijective
    ((pullbackStalkIso k (cylProj E) (cylIncl E t x)).inv.app F)).1 inferInstance
  obtain ⟨b, rfl⟩ := h0.2 a
  obtain ⟨V, hV, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf b
  let u := d.hom.app _ (pullbackSection (cylProj E) f)
  have h1 (s : unitInterval) : (stalk k (cylIncl E s x)).map d
      (((pullbackStalkIso k (cylProj E) (cylIncl E s x)).inv.app F) (F.presheaf.germ V x hV f)) =
        ((pullback k (cylProj E)).obj G).presheaf.germ ((Opens.map (cylProj E)).obj V)
          (cylIncl E s x) hV u := by
    refine (congrArg _ (germ_pullbackSection (cylProj E) f (cylIncl E s x) hV).symm).trans ?_
    exact TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map (cylProj E)).obj V)
      (cylIncl E s x) hV d.hom _
  have h2 : (stalk k (cylIncl E 0 x)).map d = 0 := by
    refine (NatIso.naturality_1 (pullbackStalkIso k (cylIncl E 0) x) d).symm.trans ?_
    rw [Functor.comp_map, hd, Functor.map_zero, zero_comp, comp_zero]
  have h3 := (h1 0).symm
  rw [h2] at h3
  exact (h1 t).trans (germ_eq_zero hV u (s := 0) (h3.trans rfl) t)

/-- The case of degree zero. -/
private theorem bijective_extPullback_cylProj_zero (F G : ModuleSheaf k E) :
    Function.Bijective (extPullback (cylProj E) : Ext.{u} F G 0 → _) := by
  have hi : cylIncl E 0 ≫ cylProj E = 𝟙 E := rfl
  refine ⟨injective_extPullback_of_comp_eq_id hi F G 0, fun β => ?_⟩
  have h8 : Function.Bijective fun a : Ext.{u} F G 0 =>
      extPullback (cylIncl E 0) (extPullback (cylProj E) a) := by
    rw [← bijective_extPullback_comp_iff, hi]
    exact bijective_extPullback_of_isIso _ F G 0
  obtain ⟨γ, hγ⟩ := h8.2 (extPullback (cylIncl E 0) β)
  refine ⟨γ, sub_eq_zero.1 ?_⟩
  have h9 : extPullback (cylIncl E 0) (extPullback (cylProj E) γ - β) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hγ
  obtain ⟨d, hd⟩ := (Ext.mk₀_bijective _ _).2 (extPullback (cylProj E) γ - β)
  rw [← hd, extPullback_mk₀, Ext.mk₀_eq_zero_iff] at h9
  rw [← hd, eq_zero_of_map_cylIncl_eq_zero d h9, Ext.mk₀_zero]

/-- This instance makes the search for colimits of sheaves short. -/
instance hasColimitsOfSize : HasColimitsOfSize.{u, u} (ModuleSheaf k X) :=
  Sheaf.instHasColimitsOfSize

/-- A family of sections of `F` that contains the germs of all sections gives an epimorphism from a
sum of free sheaves to `F`. -/
private theorem epi_sigmaDesc {F : ModuleSheaf k X} {ι : Type u} {V : ι → Opens X}
    (s : ∀ i, (free k X).obj (V i) ⟶ F)
    (h : ∀ (W : Opens X) (f : (free k X).obj W ⟶ F), ∀ x ∈ W, ∃ (i : ι) (hi : V i ≤ W),
      x ∈ V i ∧ s i = (free k X).map (homOfLE hi) ≫ f) : Epi (Sigma.desc s) := by
  refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).1
    ((TopCat.Presheaf.isLocallySurjective_iff _).2 fun W f x hx => ?_)
  obtain ⟨i, hi, hx', h1⟩ := h W (freeHomEquiv.symm f) x hx
  refine ⟨V i, hi, ⟨freeHomEquiv (Sigma.ι (fun i => (free k X).obj (V i)) i), ?_⟩, hx'⟩
  refine (freeHomEquiv_comp _ (Sigma.desc s)).symm.trans ?_
  rw [Sigma.ι_comp_desc, h1, freeHomEquiv_map_comp, AddEquiv.apply_symm_apply]
  rfl

/-- A class on the inverse image of a sum of free sheaves is zero if it is zero on the summands. -/
private theorem sigmaDesc_comp_eq_zero (f : X ⟶ Y) {F : ModuleSheaf k Y} {K : ModuleSheaf k X}
    {ι : Type u} {V : ι → Opens Y} (s : ∀ i, (free k Y).obj (V i) ⟶ F) {n : ℕ}
    (α : Ext.{u} ((pullback k f).obj F) K n)
    (h : ∀ i, (Ext.mk₀ ((pullback k f).map (s i))).comp α (zero_add n) = 0) :
    (Ext.mk₀ ((pullback k f).map (Sigma.desc s))).comp α (zero_add n) = 0 := by
  have : PreservesColimitsOfSize.{u, u} (pullback k f) := (adj k f).leftAdjoint_preservesColimits
  refine Ext.eq_zero_of_isColimit (isColimitCofanMkObjOfIsColimit (pullback k f) _ _
    (coproductIsCoproduct fun i => (free k Y).obj (V i))) _ fun i => ?_
  refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm.trans (Eq.trans ?_ (h i))
  refine congrArg (fun x : Ext.{u} _ _ 0 => x.comp α (zero_add n)) ?_
  refine (Ext.mk₀_comp_mk₀ _ _).trans (congrArg _ ?_)
  refine ((pullback k f).map_comp _ _).symm.trans (congrArg _ ?_)
  exact Sigma.ι_comp_desc _ _

/-- The step of the induction: a class of positive degree on `q⁻¹ F` becomes zero on `q⁻¹ F'` for
an epimorphism `F' ⟶ F`. -/
private theorem exists_epi_comp_eq_zero {F G : ModuleSheaf k E} {n : ℕ} (hn : n ≠ 0)
    (α : Ext.{u} ((pullback k (cylProj E)).obj F) ((pullback k (cylProj E)).obj G) n) :
    ∃ (F' : ModuleSheaf k E) (e : F' ⟶ F), Epi e ∧
      (Ext.mk₀ ((pullback k (cylProj E)).map e)).comp α (zero_add n) = 0 := by
  let ι := {j : Σ V : Opens E, ((free k E).obj V ⟶ F) //
    (Ext.mk₀ ((pullback k (cylProj E)).map j.2)).comp α (zero_add n) = 0}
  refine ⟨_, Sigma.desc fun j : ι => j.1.2, epi_sigmaDesc _ fun V f x hx => ?_,
    sigmaDesc_comp_eq_zero _ _ α fun j => j.2⟩
  -- the class on the free sheaf `P_{V × [0, 1]}`
  let w := (freePullbackIso k (cylProj E)).inv
  obtain ⟨V', h, hx', h1⟩ := exists_res_preimage_eq_zero hx hn
    ((Ext.mk₀ (w.app V ≫ (pullback k (cylProj E)).map f)).comp α (zero_add n))
  rw [res] at h1
  refine ⟨⟨⟨V', (free k E).map (homOfLE h) ≫ f⟩, ?_⟩, h, hx', rfl⟩
  have h2 : (free k _).map (homOfLE ((Opens.map (cylProj E)).map (homOfLE h)).le) ≫ w.app V ≫
      (pullback k (cylProj E)).map f =
        w.app V' ≫ (pullback k (cylProj E)).map ((free k E).map (homOfLE h) ≫ f) := by
    rw [Functor.map_comp]
    exact w.naturality_assoc (homOfLE h) _
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, h2, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero] at h1
  exact (Ext.mk₀_comp_eq_zero_iff_of_isIso (w.app V') _).1 h1

/-- **Homotopy invariance.** Let `q : E × [0, 1] ⟶ E` be the projection. The inverse image
`Extⁿ(F, G) → Extⁿ(q⁻¹ F, q⁻¹ G)` is bijective. -/
theorem bijective_extPullback_cylProj (F G : ModuleSheaf k E) (n : ℕ) :
    Function.Bijective (extPullback (cylProj E) : Ext.{u} F G n → _) := by
  induction n generalizing F with
  | zero => exact bijective_extPullback_cylProj_zero F G
  | succ n ih =>
    refine ⟨injective_extPullback_of_comp_eq_id (i := cylIncl E 0) rfl F G _, fun α => ?_⟩
    obtain ⟨F', e, he, h⟩ := exists_epi_comp_eq_zero n.succ_ne_zero α
    let S := ShortComplex.mk _ _ (kernel.condition e)
    have hS : S.ShortExact :=
      { exact := S.exact_of_f_is_kernel (kernelIsKernel e) }
    have hS' := hS.map_of_exact (pullback k (cylProj E))
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hS' _ α h (Nat.add_comm 1 n)
    obtain ⟨γ, rfl⟩ := (ih S.X₁).2 β
    refine ⟨hS.extClass.comp γ (Nat.add_comm 1 n), ?_⟩
    rw [extPullback_comp]
    refine Eq.trans ?_ hβ
    exact congrArg (fun x : Ext.{u} _ _ 1 => x.comp (extPullback (cylProj E) γ) (Nat.add_comm 1 n))
      (extPullback_extClass (cylProj E) hS)

end Cylinder

/-! ### Homotopies -/

/-- **The homotopy lemma for one class.** Let `h : E × [0, 1] ⟶ E'`, and let the inverse images of
`F` and `G` under `h` be isomorphic to inverse images of sheaves on `E`. If the inverse image of a
class under `h(·, s)` is zero for one `s`, then for all. -/
theorem extPullback_cylIncl_comp_eq_zero_iff {E E' : TopCat.{u}}
    (h : TopCat.of (E × TopCat.I.{u}) ⟶ E') {F G : ModuleSheaf k E'} {F₀ G₀ : ModuleSheaf k E}
    (e : (pullback k h).obj F ≅ (pullback k (cylProj E)).obj F₀)
    (e' : (pullback k h).obj G ≅ (pullback k (cylProj E)).obj G₀) {n : ℕ} (a : Ext.{u} F G n)
    (s t : unitInterval) :
    extPullback (cylIncl E s ≫ h) a = 0 ↔ extPullback (cylIncl E t ≫ h) a = 0 := by
  obtain ⟨x, hx⟩ := Ext.exists_isoRel e e' (extPullback h a)
  obtain ⟨γ, rfl⟩ := (bijective_extPullback_cylProj _ _ n).2 x
  have h1 (t : unitInterval) : γ = 0 ↔ extPullback (cylIncl E t ≫ h) a = 0 := by
    have h2 := isoRel_extPullback_comp (cylIncl E t) (cylProj E) γ
    have h3 : cylIncl E t ≫ cylProj E = 𝟙 E := rfl
    rw [h3] at h2
    exact ((((isoRel_extPullback_id γ).symm.trans h2).trans
      (isoRel_extPullback (cylIncl E t) hx).symm).trans
        (isoRel_extPullback_comp (cylIncl E t) h a).symm).eq_zero_iff
  exact (h1 s).symm.trans (h1 t)

/-- A class on `O` is zero if its restriction to `B` is zero, where `B` is a deformation retract of
`O`. -/
private theorem eq_zero_of_extPullback_eq_zero {O B : TopCat.{u}} {q : O ⟶ B} {i : B ⟶ O}
    (h : TopCat.of (O × TopCat.I.{u}) ⟶ O) (h₀ : cylIncl O 0 ≫ h = 𝟙 O)
    (h₁ : cylIncl O 1 ≫ h = q ≫ i) (hq : h ≫ q = cylProj O ≫ q) {F G : ModuleSheaf k B} {n : ℕ}
    (β : Ext.{u} ((pullback k q).obj F) ((pullback k q).obj G) n) (hβ : extPullback i β = 0) :
    β = 0 := by
  let e (F : ModuleSheaf k B) : (pullback k h).obj ((pullback k q).obj F) ≅
      (pullback k (cylProj O)).obj ((pullback k q).obj F) :=
    (pullbackComp k h q).symm.app F ≪≫ eqToIso (by rw [hq]) ≪≫ (pullbackComp k _ q).app F
  have h2 := (extPullback_cylIncl_comp_eq_zero_iff h (e F) (e G) β 1 0).1
    (by rw [h₁, extPullback_comp_eq_zero_iff, hβ, map_zero])
  rw [h₀] at h2
  exact (isoRel_extPullback_id β).eq_zero_iff.1 h2

private theorem bijective_of_comp {A B C : Type*} [AddCommGroup B] [AddCommGroup C] (f : B →+ C)
    {g : A → B} (hf : ∀ b, f b = 0 → b = 0) (h : Function.Bijective fun a => f (g a)) :
    Function.Bijective g :=
  ⟨h.1.of_comp, fun b => (h.2 (f b)).imp fun _ ha =>
    (injective_iff_map_eq_zero f).2 hf ha⟩

/-- **Homotopy equivalences.** Let `q : O ⟶ B` have the section `i`, and let `h : O × [0, 1] ⟶ O`
be a homotopy over `B` from the identity to `i ∘ q`. Then `Extⁿ(F, G) → Extⁿ(q⁻¹ F, q⁻¹ G)` is
bijective. -/
theorem bijective_extPullback_of_homotopy {O B : TopCat.{u}} {q : O ⟶ B} {i : B ⟶ O}
    (hi : i ≫ q = 𝟙 B) (h : TopCat.of (O × TopCat.I.{u}) ⟶ O) (h₀ : cylIncl O 0 ≫ h = 𝟙 O)
    (h₁ : cylIncl O 1 ≫ h = q ≫ i) (hq : h ≫ q = cylProj O ≫ q) (F G : ModuleSheaf k B) (n : ℕ) :
    Function.Bijective (extPullback q : Ext.{u} F G n → _) := by
  have h2 := bijective_extPullback_of_isIso (𝟙 B) F G n
  rw [← hi, bijective_extPullback_comp_iff] at h2
  exact bijective_of_comp (extPullback i) (eq_zero_of_extPullback_eq_zero h h₀ h₁ hq) h2

/-! ### Constant coefficients -/

section Constant

variable {X Y : TopCat.{u}} {M N : ModuleCat.{u} k} {n : ℕ}

/-- **Homotopic maps induce the same map** on the extensions of constant sheaves. -/
theorem extConstPullback_eq_of_homotopic {f₀ f₁ : X ⟶ Y} (h : f₀.hom.Homotopic f₁.hom) :
    extConstPullback M N n f₀ = extConstPullback M N n f₁ := by
  obtain ⟨H⟩ := h
  let h : TopCat.of (X × TopCat.I.{u}) ⟶ Y :=
    TopCat.ofHom ⟨fun p => H (TopCat.I.homeomorph p.2, p.1), by fun_prop⟩
  have h₀ : cylIncl X 0 ≫ h = f₀ := by
    ext x
    exact H.apply_zero x
  have h₁ : cylIncl X 1 ≫ h = f₁ := by
    ext x
    exact H.apply_one x
  ext a
  -- the class on the cylinder is the inverse image of a class `b` on `X`
  obtain ⟨b, hb⟩ := ((bijective_extConstPullback_iff (cylProj X)).2
    (bijective_extPullback_cylProj _ _ n)).2 (extConstPullback M N n h a)
  have key (t : unitInterval) : extConstPullback M N n (cylIncl X t ≫ h) a = b := by
    rw [extConstPullback_comp, ← hb, ← extConstPullback_comp]
    exact extConstPullback_id b
  rw [← h₀, ← h₁, key, key]

/-- Let `f₀` and `f₁` be homotopic. A class with constant coefficients has the inverse image zero
under `f₀` if and only if it has the inverse image zero under `f₁`. -/
theorem extPullback_const_eq_zero_iff_of_homotopic {f₀ f₁ : X ⟶ Y} (h : f₀.hom.Homotopic f₁.hom)
    (a : Ext.{u} ((const k Y).obj M) ((const k Y).obj N) n) :
    extPullback f₀ a = 0 ↔ extPullback f₁ a = 0 := by
  rw [← extConstPullback_eq_zero_iff, extConstPullback_eq_of_homotopic h,
    extConstPullback_eq_zero_iff]

/-- If `g ≫ f` is homotopic to the identity, then `g^* ∘ f^*` is the identity. -/
theorem extConstPullback_extConstPullback_of_homotopic {f : X ⟶ Y} {g : Y ⟶ X}
    (h : (g ≫ f).hom.Homotopic (𝟙 Y : Y ⟶ Y).hom)
    (a : Ext.{u} ((const k Y).obj M) ((const k Y).obj N) n) :
    extConstPullback M N n g (extConstPullback M N n f a) = a := by
  rw [← extConstPullback_comp, extConstPullback_eq_of_homotopic h, extConstPullback_id]

/-- **Two maps that are inverse to each other up to homotopy induce isomorphisms** of the extensions
of constant sheaves, for example of the cohomology groups. -/
theorem bijective_extConstPullback_of_homotopic {f : X ⟶ Y} {g : Y ⟶ X}
    (h : (g ≫ f).hom.Homotopic (𝟙 Y : Y ⟶ Y).hom) (h' : (f ≫ g).hom.Homotopic (𝟙 X : X ⟶ X).hom) :
    Function.Bijective (extConstPullback M N n f) :=
  ⟨Function.LeftInverse.injective (extConstPullback_extConstPullback_of_homotopic h),
    Function.RightInverse.surjective (extConstPullback_extConstPullback_of_homotopic h')⟩

/-- **A homotopy equivalence `X ≃ Y` induces an isomorphism of the extensions of constant
sheaves.** -/
theorem bijective_extConstPullback_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) :
    Function.Bijective (extConstPullback M N n (TopCat.ofHom e.toFun)) :=
  bijective_extConstPullback_of_homotopic (g := TopCat.ofHom e.invFun) e.right_inv e.left_inv

/-- The same for the inverse images of the constant sheaves, without the canonical isomorphisms. -/
theorem bijective_extPullback_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) : Function.Bijective (extPullback (TopCat.ofHom e.toFun) :
      Ext.{u} ((const k (TopCat.of Y)).obj M) ((const k (TopCat.of Y)).obj N) n → _) :=
  (bijective_extConstPullback_iff _).1 (bijective_extConstPullback_of_homotopyEquiv e)

end Constant

/-! ### Contractible spaces -/

section Contractible

/-- Let `x` be a point of `X` whose only neighborhood is `X`. Then `X` has no cohomology in positive
degrees. -/
theorem ext_const_eq_zero_of_forall_eq_top {X : TopCat.{u}} (x : X)
    (h : ∀ U : Opens X, x ∈ U → U = ⊤) {G : ModuleSheaf k X} {n : ℕ} (hn : n ≠ 0)
    (a : Ext.{u} ((const k X).obj (.of k k)) G n) : a = 0 := by
  rw [← Ext.mk₀_comp_eq_zero_iff_of_isIso (freeTopIso k X).hom]
  obtain ⟨W, hW, hx, h1⟩ := exists_free_map_comp_eq_zero (Opens.mem_top x) hn
    ((Ext.mk₀ (freeTopIso k X).hom).comp a (zero_add n))
  obtain rfl := h W hx
  have h2 : (free k X).map (homOfLE hW) = 𝟙 _ := (free k X).map_id _
  rwa [h2, Ext.mk₀_id_comp] at h1

private theorem eq_zero_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Injective f) {a : A} (h : f a = 0) : a = 0 := (map_eq_zero_iff f hf).1 h

variable {E : Type u} [TopologicalSpace E]

/-- **A contractible space has no cohomology in positive degrees**, with constant coefficients. -/
theorem ext_const_eq_zero_of_contractibleSpace [ContractibleSpace E] {M : ModuleCat.{u} k} {n : ℕ}
    (hn : n ≠ 0)
    (a : Ext.{u} ((const k (TopCat.of E)).obj (.of k k)) ((const k (TopCat.of E)).obj M) n) :
    a = 0 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv PUnit.{u + 1} E
  refine eq_zero_of_injective _ (bijective_extConstPullback_of_homotopyEquiv e).1 ?_
  exact ext_const_eq_zero_of_forall_eq_top PUnit.unit
    (fun U hU => Opens.ext (Set.eq_univ_of_forall fun _ => hU)) hn _

/-- **Mayer–Vietoris with contractible sets.** Let `X` be the union of two contractible open subsets
`U` and `V`. Then `Hⁿ(U ∩ V; M) ≅ Hⁿ⁺¹(X; M)` for `n > 0`. -/
theorem nonempty_mayerVietoris_equiv_of_contractibleSpace {X : TopCat.{u}} (U V : Opens X)
    [ContractibleSpace U] [ContractibleSpace V] (hUV : U ⊔ V = ⊤) (M : ModuleCat.{u} k) {n : ℕ}
    (hn : n ≠ 0) :
    Nonempty (Ext.{u} ((const k (TopCat.of (U ⊓ V : Opens X))).obj (.of k k))
        ((const k (TopCat.of (U ⊓ V : Opens X))).obj M) n ≃+
      Ext.{u} ((const k X).obj (.of k k)) ((const k X).obj M) (n + 1)) := by
  obtain ⟨e⟩ := nonempty_mayerVietoris_equiv U V ((const k X).obj M) hUV n fun W hW m hm a => by
    have : ContractibleSpace W := by
      rcases hW with rfl | rfl <;> infer_instance
    have hm' : m ≠ 0 := by
      rcases hm with rfl | rfl
      exacts [hn, n.succ_ne_zero]
    obtain ⟨b, hb⟩ := Ext.exists_isoRel (Iso.refl _) ((constPullbackIso k (openIncl W)).app M) a
    exact hb.eq_zero_iff.2 (ext_const_eq_zero_of_contractibleSpace hm' b)
  exact ⟨(Ext.congrIso (Iso.refl _) ((constPullbackIso k (openIncl (U ⊓ V))).app M)).symm.trans e⟩

end Contractible

end ModuleSheaf
