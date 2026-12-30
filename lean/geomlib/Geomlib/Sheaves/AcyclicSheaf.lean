/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.OpenRestriction
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.Forget

/-!
# Sheaves for which the open sets have no cohomology

Let `X` be a topological space and `k` a ring. For an open set `V` let `P_V` be the sheaf
`(ModuleSheaf.free k X).obj V`, the constant sheaf on `V` extended by zero. So `Hom(P_V, K) = K(V)`,
and `Extⁿ(P_V, K)` is the cohomology of `V` with coefficients in `K`. This file gives two conditions
on a sheaf `K` under which this cohomology is zero in all positive degrees, for all open sets `V`.
There is no condition on the space `X`.

* `K` is flasque, that is, all restriction maps are surjective. Mathlib has the main step for
  sheaves of abelian groups (`TopCat.Sheaf.IsFlasque.epi_of_shortExact`).
* The cocycles of degree 1 split in `K`, for all families of open sets. A sheaf with partitions of
  unity has this property. An example is the sheaf of the smooth differential forms on a Hausdorff
  manifold of finite dimension, without boundary and with a countable basis of the topology:
  `DeRhamSheaf.cocyclesSplit_sheaf` in `Geomlib.Sheaves.DeRhamSheaf`.

## Main definitions

* `CategoryTheory.Abelian.IsExtAcyclic P K`: `Extⁿ(P, K) = 0` for all `n > 0`.
* `ModuleSheaf.CocyclesSplit K`: the cocycles of degree 1 split in `K`.
* `ModuleSheaf.res`: the restriction of sections, as a linear map.

## Main results

* `ModuleSheaf.isExtAcyclic_free_of_isFlasque` and `ModuleSheaf.CocyclesSplit.isExtAcyclic_free`:
  the two conditions.
* `ModuleSheaf.CocyclesSplit.surjective_app`: if the cocycles split in the first sheaf of a short
  exact sequence, then the sections of the last sheaf lift, on every open set.
* `ModuleSheaf.CocyclesSplit.pushforward`: the second condition is preserved by direct images.
-/

open CategoryTheory Limits TopologicalSpace Opposite Abelian

universe w v u

/-! ### Acyclic objects -/

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **`K` is acyclic for `P`**: `Extⁿ(P, K) = 0` for all `n > 0`. -/
def IsExtAcyclic (P K : C) : Prop :=
  ∀ ⦃n : ℕ⦄, n ≠ 0 → ∀ a : Ext.{w} P K n, a = 0

theorem IsExtAcyclic.of_injective (P K : C) [Injective K] : IsExtAcyclic.{w} P K := by
  intro n hn a
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact a.eq_zero_of_injective

/-- Let `0 → K → J → Q → 0` be exact, with `J` acyclic for `P`, and let all morphisms from `P` to
`Q` lift to `J`. If `Extⁿ(P, Q) = 0` or `n = 0`, then `Extⁿ⁺¹(P, K) = 0`. -/
theorem ext_eq_zero_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) {P : C}
    (h2 : IsExtAcyclic.{w} P S.X₂) (h : ∀ φ : P ⟶ S.X₃, ∃ ψ : P ⟶ S.X₂, ψ ≫ S.g = φ) {n : ℕ}
    (h3 : n ≠ 0 → ∀ b : Ext.{w} P S.X₃ n, b = 0) (a : Ext.{w} P S.X₁ (n + 1)) : a = 0 := by
  obtain ⟨b, rfl⟩ := Ext.covariant_sequence_exact₁ P hS a (h2 n.succ_ne_zero _) rfl
  rcases n with - | n
  · obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
    obtain ⟨ψ, rfl⟩ := h φ
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  · rw [h3 n.succ_ne_zero b, Ext.zero_comp]

/-- Let `0 → K → J → Q → 0` be exact, with `J` and `Q` acyclic for `P`. If all morphisms from `P` to
`Q` lift to `J`, then `K` is acyclic for `P`. -/
theorem IsExtAcyclic.of_shortExact {S : ShortComplex C} (hS : S.ShortExact) {P : C}
    (h2 : IsExtAcyclic.{w} P S.X₂) (h3 : IsExtAcyclic.{w} P S.X₃)
    (h : ∀ φ : P ⟶ S.X₃, ∃ ψ : P ⟶ S.X₂, ψ ≫ S.g = φ) : IsExtAcyclic.{w} P S.X₁ := by
  intro n hn a
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ext_eq_zero_of_shortExact hS h2 h (fun hn => h3 hn) a

/-- Let `0 → K → J → Q → 0` be exact. If `K` is acyclic for `P`, then all morphisms from `P` to `Q`
lift to `J`. -/
theorem IsExtAcyclic.exists_comp_eq {S : ShortComplex C} (hS : S.ShortExact) {P : C}
    (h1 : IsExtAcyclic.{w} P S.X₁) (φ : P ⟶ S.X₃) : ∃ ψ : P ⟶ S.X₂, ψ ≫ S.g = φ := by
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ P hS (Ext.mk₀ φ) rfl (h1 one_ne_zero _)
  obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
  rw [Ext.mk₀_comp_mk₀] at hb
  exact ⟨ψ, (Ext.mk₀_bijective _ _).1 hb⟩

/-- Let `0 → K → J → Q → 0` be exact. If `K` and `J` are acyclic for `P`, then `Q` is. -/
theorem IsExtAcyclic.quotient {S : ShortComplex C} (hS : S.ShortExact) {P : C}
    (h1 : IsExtAcyclic.{w} P S.X₁) (h2 : IsExtAcyclic.{w} P S.X₂) : IsExtAcyclic.{w} P S.X₃ := by
  intro n hn a
  obtain ⟨b, rfl⟩ := Ext.covariant_sequence_exact₃ P hS a rfl (h1 n.succ_ne_zero _)
  rw [h2 hn b, Ext.zero_comp]

end CategoryTheory.Abelian

namespace ModuleSheaf

variable {k : Type u} [Ring k] {X : TopCat.{u}}

/-! ### Sections -/

/-- The restriction of the sections of a sheaf to a smaller open set. -/
noncomputable def res (K : ModuleSheaf k X) {U V : Opens X} (h : U ≤ V) :
    K.obj.obj (op V) →ₗ[k] K.obj.obj (op U) :=
  (K.obj.map (homOfLE h).op).hom

theorem res_res (K : ModuleSheaf k X) {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W)
    (s : K.obj.obj (op W)) : K.res h (K.res h' s) = K.res (h.trans h') s :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    (congrArg (fun φ : K.obj.obj (op W) ⟶ K.obj.obj (op U) => φ s)
      (K.obj.map_comp (homOfLE h').op (homOfLE h).op).symm)

theorem res_self (K : ModuleSheaf k X) {U : Opens X} (s : K.obj.obj (op U)) :
    K.res le_rfl s = s :=
  congrArg (fun φ : K.obj.obj (op U) ⟶ K.obj.obj (op U) => φ s) (K.obj.map_id (op U))

theorem app_res {K L : ModuleSheaf k X} (φ : K ⟶ L) {U V : Opens X} (h : U ≤ V)
    (s : K.obj.obj (op V)) : φ.hom.app (op U) (K.res h s) = L.res h (φ.hom.app (op V) s) :=
  NatTrans.naturality_apply φ.hom (homOfLE h).op s

/-- Two sections that agree near every point are equal. -/
theorem eq_of_res_eq (K : ModuleSheaf k X) {V : Opens X} {s t : K.obj.obj (op V)}
    (h : ∀ x ∈ V, ∃ (U : Opens X) (hU : U ≤ V), x ∈ U ∧ K.res hU s = K.res hU t) : s = t := by
  choose U hU hx hs using fun x : V => h x.1 x.2
  exact TopCat.Sheaf.eq_of_locally_eq' K U V (fun x => homOfLE (hU x))
    (fun x hxV => Opens.mem_iSup.2 ⟨⟨x, hxV⟩, hx _⟩) s t hs

/-- Sections on the sets of an open cover that agree on the intersections can be glued. -/
theorem exists_res_eq (K : ModuleSheaf k X) {ι : Type u} {U : ι → Opens X} {V : Opens X}
    (hU : ∀ i, U i ≤ V) (hV : V ≤ iSup U) (s : ∀ i, K.obj.obj (op (U i)))
    (h : ∀ i j, K.res inf_le_left (s i) = K.res (inf_le_right : U i ⊓ U j ≤ _) (s j)) :
    ∃ t : K.obj.obj (op V), ∀ i, K.res (hU i) t = s i :=
  (TopCat.Sheaf.existsUnique_gluing' K U V (fun i => homOfLE (hU i)) hV s h).exists

/-- The sections are left exact: a section with the image zero comes from the kernel. -/
theorem exists_app_eq_of_app_eq_zero {S : ShortComplex (ModuleSheaf k X)} (hS : S.ShortExact)
    {V : Opens X} {s : S.X₂.obj.obj (op V)} (h : S.g.hom.app (op V) s = 0) :
    ∃ t, S.f.hom.app (op V) t = s := by
  have := hS.mono_f
  have h1 : freeHomEquiv.symm s ≫ S.g = 0 := by
    refine freeHomEquiv.injective ((freeHomEquiv_comp _ _).trans ?_)
    rw [AddEquiv.apply_symm_apply, map_zero]
    exact h
  refine ⟨freeHomEquiv (hS.exact.lift _ h1), (freeHomEquiv_comp _ _).symm.trans ?_⟩
  rw [hS.exact.lift_f, AddEquiv.apply_symm_apply]

/-- A monomorphism of sheaves is injective on the sections. -/
theorem app_injective {K L : ModuleSheaf k X} (φ : K ⟶ L) [Mono φ] (V : Opens X) :
    Function.Injective (φ.hom.app (op V)) := fun s t h => by
  refine freeHomEquiv.symm.injective ((cancel_mono φ).1 (freeHomEquiv.injective ?_))
  rw [freeHomEquiv_comp, freeHomEquiv_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact h

/-- An epimorphism of sheaves is locally surjective on the sections. -/
theorem exists_app_eq_res {K L : ModuleSheaf k X} (φ : K ⟶ L) [Epi φ] {V : Opens X}
    (s : L.obj.obj (op V)) {x : X} (hx : x ∈ V) :
    ∃ (U : Opens X) (hU : U ≤ V) (t : K.obj.obj (op U)),
      x ∈ U ∧ φ.hom.app (op U) t = L.res hU s := by
  have h := (TopCat.Sheaf.isLocallySurjective_iff_epi φ).2 inferInstance
  obtain ⟨U, hU, ⟨t, ht⟩, hxU⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 h V s x hx
  exact ⟨U, hU, t, hxU, ht⟩

/-- If the sections on `V` of the last sheaf of a short exact sequence lift, then the morphisms from
`P_V` lift. -/
private theorem exists_comp_eq {S : ShortComplex (ModuleSheaf k X)} {V : Opens X}
    (h : Function.Surjective (S.g.hom.app (op V))) (φ : (free k X).obj V ⟶ S.X₃) :
    ∃ ψ, ψ ≫ S.g = φ := by
  obtain ⟨s, hs⟩ := h (freeHomEquiv φ)
  refine ⟨freeHomEquiv.symm s, freeHomEquiv.injective ((freeHomEquiv_comp _ _).trans ?_)⟩
  rw [AddEquiv.apply_symm_apply]
  exact hs

/-! ### Flasque sheaves -/

/-- Sheaves of modules as sheaves of abelian groups. -/
private noncomputable def toAb : ModuleSheaf k X ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  sheafCompose _ (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})

private instance : (toAb (k := k) (X := X)).Additive where

private instance : PreservesFiniteLimits (toAb (k := k) (X := X)) where
  preservesFiniteLimits J _ _ := by
    have h : PreservesLimitsOfShape J (toAb (k := k) (X := X) ⋙ sheafToPresheaf _ _) :=
      inferInstanceAs (PreservesLimitsOfShape J (sheafToPresheaf _ _ ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})))
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf _ _)

private instance : (toAb (k := k) (X := X)).PreservesEpimorphisms where
  preserves {A B} g _ := by
    have h := (TopCat.Sheaf.isLocallySurjective_iff_epi g).2 inferInstance
    refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).1 ?_
    rw [TopCat.Presheaf.isLocallySurjective_iff] at h ⊢
    exact h

private theorem shortExact_toAb {S : ShortComplex (ModuleSheaf k X)} (hS : S.ShortExact) :
    (S.map toAb).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact
    { exact := ((toAb (k := k) (X := X)).preservesFiniteLimits_iff_forall_exact_map_and_mono.1
        inferInstance S hS).1
      mono_f := inferInstanceAs (Mono (toAb.map S.f))
      epi_g := inferInstanceAs (Epi (toAb.map S.g)) }

/-- If the first sheaf of a short exact sequence is flasque, then the sections of the last sheaf
lift, on every open set. -/
theorem surjective_app_of_isFlasque {S : ShortComplex (ModuleSheaf k X)} (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] (V : Opens X) : Function.Surjective (S.g.hom.app (op V)) := by
  have : TopCat.Sheaf.IsFlasque (S.map toAb).X₁ := ⟨fun i => by
    have := TopCat.Presheaf.IsFlasque.epi (F := S.X₁.obj) i
    exact inferInstanceAs
      (Epi ((forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}).map (S.X₁.obj.map i)))⟩
  exact (AddCommGrpCat.epi_iff_surjective _).1
    (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := V) (shortExact_toAb hS))

/-- A sheaf is flasque if every section extends to every larger open set. -/
theorem isFlasque_iff {K : ModuleSheaf k X} :
    TopCat.Sheaf.IsFlasque K ↔ ∀ ⦃U V : Opens X⦄ (h : U ≤ V), Function.Surjective (K.res h) :=
  ⟨fun hK _ _ h => (ModuleCat.epi_iff_surjective _).1 (hK.epi (homOfLE h).op),
    fun hK => ⟨fun i => (ModuleCat.epi_iff_surjective _).2 (hK (leOfHom i.unop))⟩⟩

theorem isFlasque_of_injective (K : ModuleSheaf k X) [Injective K] :
    TopCat.Sheaf.IsFlasque K := by
  refine isFlasque_iff.2 fun U V h s => ?_
  have := mono_free_map (k := k) (homOfLE h)
  refine ⟨freeHomEquiv (Injective.factorThru (freeHomEquiv.symm s) ((free k X).map (homOfLE h))),
    ?_⟩
  refine (freeHomEquiv_map_comp (homOfLE h) _).symm.trans ?_
  rw [Injective.comp_factorThru]
  exact freeHomEquiv.apply_symm_apply s

/-- A quotient of a flasque sheaf is flasque if all sections lift. -/
theorem isFlasque_of_surjective {K L : ModuleSheaf k X} [TopCat.Sheaf.IsFlasque K] (φ : K ⟶ L)
    (h : ∀ V, Function.Surjective (φ.hom.app (op V))) : TopCat.Sheaf.IsFlasque L := by
  refine isFlasque_iff.2 fun U V hUV s => ?_
  obtain ⟨t, rfl⟩ := h U s
  obtain ⟨t, rfl⟩ := isFlasque_iff.1 ‹_› hUV t
  exact ⟨φ.hom.app (op V) t, (app_res φ hUV t).symm⟩

/-- A sheaf in an injective sheaf, with the quotient. -/
private noncomputable abbrev injectiveComplex (K : ModuleSheaf k X) :
    ShortComplex (ModuleSheaf k X) :=
  .mk (Injective.ι K) (cokernel.π _) (cokernel.condition _)

private theorem shortExact_injectiveComplex (K : ModuleSheaf k X) :
    (injectiveComplex K).ShortExact :=
  { exact := ShortComplex.exact_cokernel _ }

/-- **The open sets have no cohomology with coefficients in a flasque sheaf.** -/
theorem isExtAcyclic_free_of_isFlasque (K : ModuleSheaf k X) [TopCat.Sheaf.IsFlasque K]
    (V : Opens X) : IsExtAcyclic.{u} ((free k X).obj V) K := by
  suffices h : ∀ (n : ℕ) (K : ModuleSheaf k X) [TopCat.Sheaf.IsFlasque K]
      (a : Ext.{u} ((free k X).obj V) K (n + 1)), a = 0 by
    intro n hn a
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact h n K a
  intro n
  induction n with
  | zero =>
    intro K _ a
    have hS := shortExact_injectiveComplex K
    exact ext_eq_zero_of_shortExact hS (.of_injective _ (Injective.under K))
      (exists_comp_eq (surjective_app_of_isFlasque hS V)) (fun h => (h rfl).elim) a
  | succ n ih =>
    intro K _ a
    have hS := shortExact_injectiveComplex K
    have := isFlasque_of_injective (Injective.under K)
    have := isFlasque_of_surjective (injectiveComplex K).g (surjective_app_of_isFlasque hS)
    exact ext_eq_zero_of_shortExact hS (.of_injective _ (Injective.under K))
      (exists_comp_eq (surjective_app_of_isFlasque hS V)) (fun _ => ih _) a

/-! ### Sheaves in which the cocycles split -/

/-- **The cocycles of degree 1 split** in the sheaf `K`: for every family `U i` of open sets and all
sections `s i j` on `U i ∩ U j` with `s i j + s j l = s i l` on `U i ∩ U j ∩ U l` there are sections
`t i` on `U i` with `s i j = t j - t i` on `U i ∩ U j`. -/
def CocyclesSplit (K : ModuleSheaf k X) : Prop :=
  ∀ ⦃ι : Type u⦄ (U : ι → Opens X) (s : ∀ i j, K.obj.obj (op (U i ⊓ U j))),
    (∀ i j l, K.res (inf_le_left : U i ⊓ U j ⊓ U l ≤ _) (s i j) +
        K.res (inf_le_inf_right _ inf_le_right) (s j l) =
          K.res (inf_le_inf_right _ inf_le_left) (s i l)) →
      ∃ t : ∀ i, K.obj.obj (op (U i)),
        ∀ i j, s i j = K.res inf_le_right (t j) - K.res inf_le_left (t i)

/-- The property depends only on the isomorphism class of the sheaf. -/
theorem CocyclesSplit.of_iso {K L : ModuleSheaf k X} (h : K.CocyclesSplit) (e : K ≅ L) :
    L.CocyclesSplit := by
  intro ι U s hs
  have h1 (V : Opens X) (x : L.obj.obj (op V)) :
      e.hom.hom.app (op V) (e.inv.hom.app (op V) x) = x :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      (congrArg (fun φ : L ⟶ L => φ.hom.app (op V) x) e.inv_hom_id)
  obtain ⟨t, ht⟩ := h U (fun i j => e.inv.hom.app _ (s i j)) fun i j l => by
    rw [← app_res, ← app_res, ← app_res, ← map_add, hs]
  refine ⟨fun i => e.hom.hom.app _ (t i), fun i j => ?_⟩
  rw [← h1 _ (s i j), ht, map_sub, app_res, app_res]

/-- The sheaf zero has only one section on every open set. -/
theorem section_eq_of_isZero {K : ModuleSheaf k X} (h : IsZero K) {V : Opens X}
    (s t : K.obj.obj (op V)) : s = t :=
  freeHomEquiv.symm.injective (h.eq_of_tgt _ _)

/-- The cocycles split in the sheaf zero. -/
theorem CocyclesSplit.of_isZero {K : ModuleSheaf k X} (h : IsZero K) : K.CocyclesSplit :=
  fun _ _ _ _ => ⟨fun _ => 0, fun _ _ => section_eq_of_isZero h _ _⟩

/-- **If the cocycles split in the first sheaf of a short exact sequence, then the sections of the
last sheaf lift**, on every open set. -/
theorem CocyclesSplit.surjective_app {S : ShortComplex (ModuleSheaf k X)} (hS : S.ShortExact)
    (h : S.X₁.CocyclesSplit) (V : Opens X) : Function.Surjective (S.g.hom.app (op V)) := by
  have := hS.mono_f
  have := hS.epi_g
  intro q
  choose U hU s hx hs using fun x : V => exists_app_eq_res S.g q x.2
  have h1 (x y : V) : S.g.hom.app (op (U x ⊓ U y))
      (S.X₂.res inf_le_right (s y) - S.X₂.res inf_le_left (s x)) = 0 := by
    rw [map_sub, app_res, app_res, hs, hs, res_res, res_res, sub_self]
  choose a ha using fun x y => exists_app_eq_of_app_eq_zero hS (h1 x y)
  obtain ⟨t, ht⟩ := h U a fun x y z => by
    apply app_injective S.f
    rw [map_add, app_res, app_res, app_res, ha, ha, ha]
    simp only [map_sub, res_res]
    abel
  obtain ⟨r, hr⟩ := S.X₂.exists_res_eq hU (fun x hxV => Opens.mem_iSup.2 ⟨⟨x, hxV⟩, hx _⟩)
    (fun x => s x - S.f.hom.app _ (t x)) fun x y => by
      have h2 := (congrArg _ (ht x y)).symm.trans (ha x y)
      rw [map_sub, app_res, app_res] at h2
      rw [map_sub, map_sub]
      rw [sub_eq_sub_iff_add_eq_add] at h2 ⊢
      rw [add_comm, ← h2, add_comm]
  refine ⟨r, S.X₃.eq_of_res_eq fun x hxV => ⟨U ⟨x, hxV⟩, hU _, hx _, ?_⟩⟩
  have h3 : S.g.hom.app (op (U ⟨x, hxV⟩)) (S.f.hom.app _ (t ⟨x, hxV⟩)) = 0 :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      (congrArg (fun φ : S.X₁ ⟶ S.X₃ => φ.hom.app _ (t ⟨x, hxV⟩)) S.zero)
  rw [← app_res, hr, map_sub, h3, sub_zero, hs]

/-- **If the cocycles of degree 1 split in `K`, then the open sets have no cohomology with
coefficients in `K`**, in all positive degrees. -/
theorem CocyclesSplit.isExtAcyclic_free {K : ModuleSheaf k X} (h : K.CocyclesSplit) (V : Opens X) :
    IsExtAcyclic.{u} ((free k X).obj V) K := by
  have hS := shortExact_injectiveComplex K
  have := isFlasque_of_injective (Injective.under K)
  have := isFlasque_of_surjective (injectiveComplex K).g (h.surjective_app hS)
  exact .of_shortExact hS (.of_injective _ (Injective.under K)) (isExtAcyclic_free_of_isFlasque _ V)
    (exists_comp_eq (h.surjective_app hS V))

/-- The condition is preserved by direct images. -/
theorem CocyclesSplit.pushforward {K : ModuleSheaf k X} {Y : TopCat.{u}} (h : K.CocyclesSplit)
    (f : X ⟶ Y) : ((pushforward k f).obj K).CocyclesSplit := fun _ U s hs =>
  h (fun i => (Opens.map f).obj (U i)) s hs

end ModuleSheaf
