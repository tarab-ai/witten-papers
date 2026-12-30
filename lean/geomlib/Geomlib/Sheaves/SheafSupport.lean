/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.SheafPullback
import Geomlib.Sheaves.StrictSupport
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# The supports of sheaves of modules

The sheaves of modules on a topological space `X` have a family of supports, in the sense of
`Geomlib.Sheaves.StrictSupport`, that is indexed by the closed subsets of `X`: a sheaf is supported
in `Z` if its stalks at the points outside `Z` are zero.

## Main definitions

* `ModuleSheaf.sheafSupport k X`: this family of supports.

## Main results

* `ModuleSheaf.sheafSupport_bot_iff`: only the zero sheaf has the empty support.
* `ModuleSheaf.hasStrictSupport_singleton`: a sheaf that is supported in a closed point has this
  point as strict support. `ModuleSheaf.hasStrictSupport_skyscraperSheaf`: for example a skyscraper
  sheaf.
-/

open CategoryTheory Limits TopologicalSpace

universe u

namespace ModuleSheaf

variable (k : Type u) [Ring k] (X : TopCat.{u})

/-- **The supports of sheaves of modules**: the sheaf `F` is supported in the closed subset `Z` if
the stalks of `F` at the points outside `Z` are zero. -/
def sheafSupport : SupportFamily (ModuleSheaf k X) (Closeds X) where
  supp Z := supportedOn k (Z : Set X)
  isSerreClass Z := inferInstanceAs (supportedOn k (X := TopCat.of X) (Z : Set X)).IsSerreClass
  supp_inf Z Z' := by
    ext F
    refine ⟨fun h => ⟨fun x hx => h x fun h' => hx h'.1, fun x hx => h x fun h' => hx h'.2⟩,
      fun h x hx => ?_⟩
    by_cases h1 : x ∈ Z
    · exact h.2 x fun h2 => hx ⟨h1, h2⟩
    · exact h.1 x h1

variable {k X}

theorem sheafSupport_supp_iff {Z : Closeds X} {F : ModuleSheaf k X} :
    (sheafSupport k X).supp Z F ↔ ∀ x ∉ Z, IsZero ((stalk k x).obj F) :=
  Iff.rfl

theorem sheafSupport_bot_iff {F : ModuleSheaf k X} : (sheafSupport k X).supp ⊥ F ↔ IsZero F :=
  ⟨fun h => F.isZero_iff_stalkFunctor_obj_isZero.2 fun x => h x id,
    fun h x _ => (stalk k x).map_isZero h⟩

/-- **A sheaf that is supported in a closed point has this point as strict support**: the smaller
closed subsets are empty. -/
theorem hasStrictSupport_singleton {x : X} (hx : IsClosed ({x} : Set X)) {F : ModuleSheaf k X}
    (hF : ∀ y ≠ x, IsZero ((stalk k y).obj F)) :
    (sheafSupport k X).HasStrictSupport F ⟨{x}, hx⟩ := by
  have key (Z : Closeds X) (hZ : Z < ⟨{x}, hx⟩) (G : ModuleSheaf k X)
      (hG : (sheafSupport k X).supp Z G) : IsZero G := by
    obtain rfl : Z = ⊥ := by
      refine Closeds.ext ((Set.subset_singleton_iff_eq.1 hZ.le).resolve_right fun h => hZ.ne ?_)
      exact Closeds.ext h
    exact sheafSupport_bot_iff.1 hG
  exact ⟨fun y hy => hF y hy, fun Z hZ G _ _ h => key Z hZ G h, fun Z hZ G _ _ h => key Z hZ G h⟩

open Classical in
/-- The skyscraper sheaf at a closed point has this point as strict support. -/
theorem hasStrictSupport_skyscraperSheaf {x : X} (hx : IsClosed ({x} : Set X))
    (V : ModuleCat.{u} k) :
    (sheafSupport k X).HasStrictSupport (skyscraperSheaf x V) ⟨{x}, hx⟩ :=
  hasStrictSupport_singleton hx fun _ hy =>
    (skyscraperPresheafStalkOfNotSpecializesIsTerminal x V fun h =>
      hy (h.mem_closed hx rfl)).isZero

end ModuleSheaf
