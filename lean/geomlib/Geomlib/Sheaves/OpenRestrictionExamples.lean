/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ClosedRestriction
import Geomlib.Sheaves.OpenRestriction

/-!
# Open subsets and free sheaves, examples

* `ModuleSheaf.freeStalkIso`: the stalk of `P_V` at a point of `V` is `k`.
* `ModuleSheaf.nonempty_free_iso_extendZero`: `P_V` is the constant sheaf `k` on `V`, extended by
  zero.
* `ModuleSheaf.nonempty_extendZero_iso_restrictDiff`: the extension by zero of `F|_O` is the kernel
  of `F ⟶ F^{X \ O}`. So the constructions for open and for closed subsets agree.
* `ModuleSheaf.exists_extPullback_openIncl_eq_zero`: a class of positive degree is zero near each
  point.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian

universe u

namespace ModuleSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}

/-! ### The free sheaves -/

/-- The stalk of `P_V` at a point of `V` is `k`. -/
noncomputable def freeStalkIso {V : Opens X} {x : X} (hx : x ∈ V) :
    (stalk k x).obj ((free k X).obj V) ≅ .of k k :=
  haveI := isIso_stalk_free_map (k := k) (homOfLE (le_top : V ≤ ⊤)) hx
  asIso ((stalk k x).map ((free k X).map (homOfLE (le_top : V ≤ ⊤)))) ≪≫
    (stalk k x).mapIso (freeTopIso k X) ≪≫ (constStalkIso k x).app (.of k k)

/-- `P_V` is the constant sheaf `k` on `V`, extended by zero. -/
theorem nonempty_free_iso_extendZero (V : Opens X) :
    Nonempty ((free k X).obj V ≅ (extendZero k (isOpenEmbedding_openIncl V)).obj
      ((const k (TopCat.of V)).obj (.of k k))) := by
  have h := isIso_extendZeroAdj_counit_app (isOpenEmbedding_openIncl V)
    (C := (free k X).obj V) (by rw [range_openIncl]; exact supportedOn_free V)
  exact ⟨(@asIso _ _ _ _ _ h).symm ≪≫
    (extendZero k (isOpenEmbedding_openIncl V)).mapIso (nonempty_pullback_free_iso V).some⟩

/-- **Example** for `ModuleSheaf.bijective_extPullback_congr`: one can define the cohomology of a
space `Y` by `P_Y` or by the constant sheaf `k`. -/
example (f : X ⟶ Y) (K : ModuleSheaf k Y) (n : ℕ) :
    Function.Bijective (extPullback f : Ext.{u} ((free k Y).obj ⊤) K n → _) ↔
      Function.Bijective (extPullback f : Ext.{u} ((const k Y).obj (.of k k)) K n → _) :=
  bijective_extPullback_congr f (freeTopIso k Y) (Iso.refl K) n

/-- **Example** for `ModuleSheaf.freeHomEquiv_freePullbackIso`: the section of `f⁻¹ K` that belongs
to the inverse image of `φ : P_V ⟶ K` has at `x` the germ of the section of `φ` at `f x`. -/
theorem germ_freeHomEquiv_pullback_map (f : X ⟶ Y) {V : Opens Y} {K : ModuleSheaf k Y}
    (φ : (free k Y).obj V ⟶ K) (x : X) (hx : f x ∈ V) :
    ((pullback k f).obj K).presheaf.germ ((Opens.map f).obj V) x hx
        (freeHomEquiv ((freePullbackIso k f).inv.app V ≫ (pullback k f).map φ)) =
      (pullbackStalkIso k f x).inv.app K (K.presheaf.germ V (f x) hx (freeHomEquiv φ)) := by
  rw [freeHomEquiv_freePullbackIso]
  exact germ_pullbackSection f _ x hx

/-- **Example** for `ModuleSheaf.free_hom_ext`: an endomorphism of `P_V` that fixes the canonical
section is the identity. -/
example (V : Opens X) (φ : (free k X).obj V ⟶ (free k X).obj V)
    (h : φ.hom.app (op V) (freeSection k V) = freeSection k V) : φ = 𝟙 _ :=
  free_hom_ext h

/-! ### Classes on open subsets -/

/-- **Example** for `ModuleSheaf.extPullback_openIncl_eq_zero_iff`: each point of `V` has a
neighborhood to which the restriction of a given class of positive degree is zero. -/
theorem exists_extPullback_openIncl_eq_zero {V : Opens X} {x : X} (hx : x ∈ V) {K : ModuleSheaf k X}
    {n : ℕ} (hn : n ≠ 0) (a : Ext.{u} ((free k X).obj V) K n) :
    ∃ W ≤ V, x ∈ W ∧ extPullback (openIncl W) a = 0 := by
  obtain ⟨W, h, hxW, hW⟩ := exists_free_map_comp_eq_zero hx hn a
  exact ⟨W, h, hxW, (extPullback_openIncl_eq_zero_iff h a).2 hW⟩

/-- **Example** for `ModuleSheaf.preservesInjectiveObjects_pullback`: let `I` be an injective sheaf
on `X`. Then `Extⁿ(F, I|_V) = 0` for `n > 0` and every sheaf `F` on the open subset `V`. -/
theorem ext_pullback_openIncl_eq_zero_of_injective (V : Opens X) (I : ModuleSheaf k X)
    [Injective I] {n : ℕ} (hn : n ≠ 0) (F : ModuleSheaf k (TopCat.of V))
    (a : Ext.{u} F ((pullback k (openIncl V)).obj I) n) : a = 0 := by
  have := preservesInjectiveObjects_pullback (k := k) (isOpenEmbedding_openIncl V)
  have : Injective ((pullback k (openIncl V)).obj I) := (pullback k (openIncl V)).injective_obj I
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact Ext.eq_zero_of_injective a

/-! ### Open and closed subsets -/

/-- The kernel of `F ⟶ F^Z` is the extension by zero of the restriction of `F` to the complement of
`Z`. -/
theorem nonempty_extendZero_iso_restrictDiff (Z : Closeds X) (F : ModuleSheaf k X) :
    Nonempty ((extendZero k (isOpenEmbedding_openIncl Z.compl)).obj
        ((pullback k (openIncl Z.compl)).obj F) ≅
      (restrictDiff k (le_top : Z ≤ ⊤)).obj F) := by
  let G := (restrictDiff k (le_top : Z ≤ ⊤)).obj F
  let j := openIncl Z.compl
  have hj : IsOpenEmbedding j := isOpenEmbedding_openIncl _
  -- `G` is zero on `Z`
  have hG : supportedOn k (Set.range j) G := by
    rw [range_openIncl]
    exact fun x hx => supportedOn_restrictDiff (le_top : Z ≤ ⊤) F x fun h => hx h.2
  have h1 := isIso_extendZeroAdj_counit_app hj hG
  -- on the complement of `Z` the sheaves `F`, `F^X` and `G` agree
  have h2 : IsIso ((toRestrictClosed k (⊤ : Closeds X)).app F) :=
    (isIso_toRestrictClosed_iff _ _).2 fun _ hx => absurd trivial hx
  have h3 : IsIso ((pullback k j).map ((restrictDiffι k (le_top : Z ≤ ⊤)).app F)) := by
    rw [isIso_iff_stalk]
    exact fun x => (isIso_stalk_pullback_map_iff j x _).2 (isIso_stalk_restrictDiffι _ F x.2)
  exact ⟨(extendZero k hj).mapIso ((pullback k j).mapIso (@asIso _ _ _ _ _ h2) ≪≫
    (@asIso _ _ _ _ _ h3).symm) ≪≫ @asIso _ _ _ _ _ h1⟩

end ModuleSheaf
