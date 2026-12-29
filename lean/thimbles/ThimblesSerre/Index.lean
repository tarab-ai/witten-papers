-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# Graded modules over a polynomial ring as functors

A graded module over `S = R[x_l, l : Fin N]` is a family of `R`-modules `M_d`, `d ∈ ℤ`, on which the monomials act.
So it is a functor on the category of degrees, whose morphisms are the monomials.

* `Idx N I`: the objects are the integers; a morphism `j ⟶ k` is a Laurent monomial `x^v`, `v : Fin N → ℤ`, of degree
  `k - j`, with `v l ≥ 0` for `l ∉ I`.  For `I = ∅` these are the monomials.
* `GrMod R N I = (Idx N I)ᵒᵖ ⥤ ModuleCat R`: the graded modules over `S[x_l⁻¹, l ∈ I]`.  The value at `k` is the part of
  degree `-k`.
* `res`, `loc`: the restriction along `Idx N ∅ ⥤ Idx N I` and its left adjoint, the localization
  `M ↦ M[x_l⁻¹, l ∈ I]`; both are exact (`loc` because `Idx N ∅ ⥤ Idx N I` is flat).
-/

universe u

open CategoryTheory Limits Opposite

namespace ThimblesSerre

/-- The category of degrees. -/
@[ext]
structure Idx (N : ℕ) (I : Set (Fin N)) : Type u where
  /-- the integer -/
  k : ℤ

variable {N : ℕ} {I : Set (Fin N)}

namespace Idx

/-- The Laurent monomials `x^v` of degree `k - j` with `v l ≥ 0` for `l ∉ I`. -/
@[ext]
structure Hom (j k : Idx.{u} N I) : Type u where
  /-- the exponents -/
  v : Fin N → ℤ
  sum_v : ∑ l, v l = k.k - j.k
  nonneg : ∀ l, l ∉ I → 0 ≤ v l

instance : Category.{u} (Idx.{u} N I) where
  Hom := Hom
  id j := ⟨0, by simp, fun _ _ => le_rfl⟩
  comp f g := ⟨f.v + g.v, by simp [Finset.sum_add_distrib, f.sum_v, g.sum_v],
    fun l hl => add_nonneg (f.nonneg l hl) (g.nonneg l hl)⟩
  id_comp f := Hom.ext (zero_add _)
  comp_id f := Hom.ext (add_zero _)
  assoc f g h := Hom.ext (add_assoc _ _ _)

lemma id_v (j : Idx.{u} N I) : Hom.v (𝟙 j) = 0 := rfl

lemma comp_v {j k l : Idx.{u} N I} (f : j ⟶ k) (g : k ⟶ l) : Hom.v (f ≫ g) = Hom.v f + Hom.v g := rfl

lemma hom_ext {j k : Idx.{u} N I} {f g : j ⟶ k} (h : Hom.v f = Hom.v g) : f = g := Hom.ext h

/-- The monomials are Laurent monomials. -/
def incl (I : Set (Fin N)) : Idx.{u} N ∅ ⥤ Idx.{u} N I where
  obj j := ⟨j.k⟩
  map f := ⟨Hom.v f, Hom.sum_v f, fun l _ => Hom.nonneg f l (Set.notMem_empty l)⟩

lemma incl_map_v {j k : Idx.{u} N ∅} (f : j ⟶ k) : Hom.v ((incl I).map f) = Hom.v f := rfl

/-- **Localization is flat**: two Laurent monomials have a common divisor. -/
instance : RepresentablyFlat (incl.{u} I) where
  cofiltered X :=
    { nonempty := ⟨StructuredArrow.mk (Y := (⟨X.k⟩ : Idx.{u} N ∅)) (𝟙 X)⟩
      cone_objs := fun Y Z => by
        let v : Fin N → ℤ := fun l => min (Hom.v Y.hom l) (Hom.v Z.hom l)
        let W : Idx.{u} N ∅ := ⟨X.k + ∑ l, v l⟩
        have hY : Hom.v Y.hom = v + (Hom.v Y.hom - v) := by abel
        have hZ : Hom.v Z.hom = v + (Hom.v Z.hom - v) := by abel
        have sY : ∑ l, Hom.v Y.hom l = Y.right.k - X.k := Hom.sum_v Y.hom
        have sZ : ∑ l, Hom.v Z.hom l = Z.right.k - X.k := Hom.sum_v Z.hom
        let w : X ⟶ (incl I).obj W := ⟨v, by change _ = X.k + ∑ l, v l - X.k; ring,
          fun l hl => le_min (Hom.nonneg Y.hom l hl) (Hom.nonneg Z.hom l hl)⟩
        let fY : W ⟶ Y.right := ⟨Hom.v Y.hom - v, by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib, sY]; change _ = Y.right.k - (X.k + ∑ l, v l); ring,
          fun l _ => sub_nonneg.mpr (min_le_left _ _)⟩
        let fZ : W ⟶ Z.right := ⟨Hom.v Z.hom - v, by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib, sZ]; change _ = Z.right.k - (X.k + ∑ l, v l); ring,
          fun l _ => sub_nonneg.mpr (min_le_right _ _)⟩
        exact ⟨StructuredArrow.mk w, StructuredArrow.homMk fY (hom_ext hY.symm),
          StructuredArrow.homMk fZ (hom_ext hZ.symm), trivial⟩
      cone_maps := fun Y Z f g => by
        refine ⟨Y, 𝟙 Y, ?_⟩
        have h : f = g := by
          refine StructuredArrow.hom_ext _ _ (hom_ext ?_)
          have h1 := congrArg Hom.v ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)
          exact add_left_cancel (h1 : Hom.v Y.hom + Hom.v f.right = Hom.v Y.hom + Hom.v g.right)
        rw [h] }

end Idx

/-- **The graded modules** over `R[x_l][x_l⁻¹, l ∈ I]`. -/
abbrev GrMod (R : Type u) [CommRing R] (N : ℕ) (I : Set (Fin N)) : Type (u + 1) :=
  (Idx.{u} N I)ᵒᵖ ⥤ ModuleCat.{u} R

section
variable (R : Type u) [CommRing R] (I : Set (Fin N))

/-- The restriction to `R[x_l]`. -/
abbrev res : GrMod R N I ⥤ GrMod R N ∅ := (Functor.whiskeringLeft _ _ _).obj (Idx.incl I).op

/-- **The localization `M ↦ M[x_l⁻¹, l ∈ I]`**. -/
noncomputable abbrev loc : GrMod R N ∅ ⥤ GrMod R N I := (Idx.incl I).op.lan

/-- The localization is left adjoint to the restriction. -/
noncomputable def locAdj : loc R I ⊣ res R I := (Idx.incl I).op.lanAdjunction _

instance : PreservesFiniteLimits (loc R I) := lan_preservesFiniteLimits_of_flat _ _

instance : PreservesFiniteColimits (loc R I) :=
  have := (locAdj R I).leftAdjoint_preservesColimits
  inferInstance

instance : (loc R I).Additive := (locAdj R I).left_adjoint_additive

end

end ThimblesSerre
