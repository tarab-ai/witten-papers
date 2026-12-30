/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.BoundedDevissage
import Geomlib.Sheaves.NormalizedSplitting
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The canonical splitting of a sum of two terms

Let `M` be an object in degree `0` of a triangulated category with a t-structure, and
`X = M⟦2⟧ ⊞ M`. The morphism `η = !![0, y; 1, x] : X ⟶ X⟦2⟧`, with `x : M ⟶ M⟦2⟧` and
`y : M ⟶ M⟦2⟧⟦2⟧`, satisfies the hypothesis of the relative hard Lefschetz theorem. The given
decomposition of `X` is the canonical one if and only if `x = 0`. If `x ≠ 0`, then `X` has more than
one splitting, but only one that is normalized. Up to a shift, this is the shape of the direct image
of the constant sheaf for a bundle of projective lines, with the relation
`η ^ 2 = x * η + y` for the class `η` of a line bundle.

If there is a morphism `x : M ⟶ M⟦2⟧` that is not zero, there is also an object without a splitting:
the object `X` in a distinguished triangle `M⟦1⟧ ⟶ X ⟶ M ⟶ M⟦2⟧` with the morphism `x`.

For a morphism `x ≠ 0` we take the derived category of the ring `ℚ[ε]` of dual numbers and the
residue field `M = ℚ`.

## Main results

* `SplittingExamples.isLefschetz_twoTermHom`,
  `SplittingExamples.isNormalized_twoTermDecomposition_iff`,
  `SplittingExamples.existsUnique_isNormalized_twoTerm`: the object `M⟦2⟧ ⊞ M`.
* `SplittingExamples.isEmpty_splitting_of_distTriang`: this object `X` has no splitting.
* `SplittingExamples.extClass_comp_extClass_ne_zero`: the square of the class of an exact sequence
  `0 → M → P → M → 0`, `P` projective, is not zero if the sequence is not split.
* `SplittingExamples.exists_isLefschetz_not_isNormalized`,
  `SplittingExamples.exists_isEmpty_splitting`: the examples for the ring `ℚ[ε]`.
-/

open CategoryTheory Limits Pretriangulated Triangulated Finset
open scoped ZeroObject DualNumber

universe v u

namespace SplittingExamples

open CategoryTheory.Triangulated.TStructure CategoryTheory.ShiftedEnd

section TwoTerm

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {t : TStructure C}
  (M : C) [t.IsLE M 0] [t.IsGE M 0]

/-- The object `M⟦2⟧ ⊞ M`. -/
noncomputable abbrev twoTerm : C := M⟦(2 : ℤ)⟧ ⊞ M

/-- The decomposition of `M⟦2⟧ ⊞ M`, where `M` is an object in degree `0`: the first summand has the
degree `-2`, the second one the degree `0`. -/
noncomputable def twoTermDecomposition : t.DegreeDecomposition (twoTerm M) where
  obj
    | .ofNat 0 => M
    | .negSucc 1 => M⟦(2 : ℤ)⟧
    | _ => 0
  ι
    | .ofNat 0 => biprod.inr
    | .negSucc 1 => biprod.inl
    | .ofNat (_ + 1) | .negSucc 0 | .negSucc (_ + 2) => 0
  π
    | .ofNat 0 => biprod.snd
    | .negSucc 1 => biprod.fst
    | .ofNat (_ + 1) | .negSucc 0 | .negSucc (_ + 2) => 0
  support := {-2, 0}
  isLE
    | .ofNat 0 => inferInstanceAs (t.IsLE M 0)
    | .negSucc 1 => show t.IsLE (M⟦(2 : ℤ)⟧) (-2) from t.isLE_shift M 0 2 (-2) (by norm_num)
    | .ofNat (_ + 1) | .negSucc 0 | .negSucc (_ + 2) => t.isLE_of_isZero (isZero_zero C) _
  isGE
    | .ofNat 0 => inferInstanceAs (t.IsGE M 0)
    | .negSucc 1 => show t.IsGE (M⟦(2 : ℤ)⟧) (-2) from t.isGE_shift M 0 2 (-2) (by norm_num)
    | .ofNat (_ + 1) | .negSucc 0 | .negSucc (_ + 2) => t.isGE_of_isZero (isZero_zero C) _
  ι_π
    | .ofNat 0 => biprod.inr_snd
    | .negSucc 1 => biprod.inl_fst
    | .ofNat (_ + 1) | .negSucc 0 | .negSucc (_ + 2) => (isZero_zero C).eq_of_src _ _
  ι_π_of_ne {n m} h := by
    match n, m with
    | .ofNat 0, .ofNat 0 => exact absurd rfl h
    | .negSucc 1, .negSucc 1 => exact absurd rfl h
    | .ofNat 0, .negSucc 1 => exact biprod.inr_fst
    | .negSucc 1, .ofNat 0 => exact biprod.inl_snd
    | .ofNat (_ + 1), _ | .negSucc 0, _ | .negSucc (_ + 2), _ => exact zero_comp
    | _, .ofNat (_ + 1) | _, .negSucc 0 | _, .negSucc (_ + 2) => exact comp_zero
  sum_π_ι := by
    rw [sum_pair (by norm_num)]
    exact biprod.total

private theorem isZero_obj {n : ℤ} (h : n ≠ -2) (h' : n ≠ 0) :
    IsZero ((twoTermDecomposition (t := t) M).obj n) := by
  match n with
  | .ofNat 0 => exact absurd rfl h'
  | .negSucc 1 => exact absurd rfl h
  | .ofNat (_ + 1) | .negSucc 0 | .negSucc (_ + 2) => exact isZero_zero C

/-- The morphism `η : X ⟶ X⟦2⟧`, `X = M⟦2⟧ ⊞ M`, that is the identity `M⟦2⟧ ⟶ M⟦2⟧` from the first
summand to the second one, `x` on the second summand, and `y` from the second summand to the first
one. As a matrix, `η = !![0, y; 1, x]`. -/
noncomputable def twoTermHom (x : M ⟶ M⟦(2 : ℤ)⟧) (y : M ⟶ M⟦(2 : ℤ)⟧⟦(2 : ℤ)⟧) :
    ShiftedHom (twoTerm M) (twoTerm M) (2 : ℤ) :=
  biprod.fst ≫ biprod.inr⟦(2 : ℤ)⟧' + biprod.snd ≫ x ≫ biprod.inr⟦(2 : ℤ)⟧' +
    biprod.snd ≫ y ≫ biprod.inl⟦(2 : ℤ)⟧'

variable {M} (x : M ⟶ M⟦(2 : ℤ)⟧) (y : M ⟶ M⟦(2 : ℤ)⟧⟦(2 : ℤ)⟧)

private theorem inl_twoTermHom_snd :
    biprod.inl ≫ twoTermHom M x y ≫ biprod.snd⟦(2 : ℤ)⟧' = 𝟙 (M⟦(2 : ℤ)⟧) := by
  simp [twoTermHom, ← Functor.map_comp]

private theorem inl_twoTermHom_fst :
    biprod.inl ≫ twoTermHom M x y ≫ biprod.fst⟦(2 : ℤ)⟧' = 0 := by
  simp [twoTermHom, ← Functor.map_comp]

private theorem inr_twoTermHom_snd :
    biprod.inr ≫ twoTermHom M x y ≫ biprod.snd⟦(2 : ℤ)⟧' = x := by
  simp [twoTermHom, ← Functor.map_comp]

/-- The object `M⟦2⟧ ⊞ M` is bounded and has a splitting. -/
example [IsTriangulated C] : t.bounded (twoTerm M) ∧ Nonempty (t.Splitting (twoTerm M)) :=
  nonempty_splitting_iff.2 ⟨twoTermDecomposition M⟩

/-- `η` satisfies the hypothesis of the relative hard Lefschetz theorem with the centre `-1`. -/
theorem isLefschetz_twoTermHom [IsTriangulated C] : t.IsLefschetz (twoTermHom M x y) (-1) := by
  refine ((twoTermDecomposition M).isLefschetz_iff _ _).2 fun k => ?_
  match k with
  | 0 => exact ⟨0, (isZero_obj M (by norm_num) (by norm_num)).eq_of_src _ _, IsZero.eq_of_src
      ((shiftFunctor C _).map_isZero (isZero_obj M (by norm_num) (by norm_num))) _ _⟩
  | 1 =>
    have h : (twoTermHom M x y).pow 1 = twoTermHom M x y :=
      (ShiftedHom.mk₀_comp _ _ _ _).trans (Category.id_comp _)
    change IsIso (biprod.inl ≫ (twoTermHom M x y).pow 1 ≫ biprod.snd⟦(2 : ℤ)⟧')
    rw [h, inl_twoTermHom_snd]
    infer_instance
  | k + 2 =>
    exact ⟨0, (isZero_obj M (by push_cast; lia) (by push_cast; lia)).eq_of_src _ _, IsZero.eq_of_src
      ((shiftFunctor C _).map_isZero (isZero_obj M (by push_cast; lia) (by push_cast; lia))) _ _⟩

/-- So `M⟦2⟧ ⊞ M` is the direct sum of its cohomology objects. -/
example [IsTriangulated C] (hX : t.bounded (twoTerm M)) :
    ∃ S : Finset ℤ, (∀ n ∉ S, IsZero ((t.coh n).obj (twoTerm M))) ∧
      Nonempty ((⨁ fun n : S => (t.coh n).obj (twoTerm M)) ≅ twoTerm M) :=
  (isLefschetz_twoTermHom (0 : M ⟶ M⟦(2 : ℤ)⟧) 0).nonempty_iso hX

/-- For every splitting of `M⟦2⟧ ⊞ M` the components of the powers of `η` are isomorphisms; for `x`
and `y` that are not zero this is not visible from the definition of `η`. -/
example [IsTriangulated C] (hX : t.bounded (twoTerm M)) (s : t.Splitting (twoTerm M)) (k : ℕ) :
    IsIso (s.ι (-1 - k) ≫ (twoTermHom M x y).pow k ≫ (s.proj hX (-1 + k))⟦(k * 2 : ℤ)⟧') :=
  (isLefschetz_iff_of_splitting s hX _ _).1 (isLefschetz_twoTermHom x y) k

/-- **An object without a splitting.** Let `M⟦1⟧ ⟶ X ⟶ M ⟶ M⟦2⟧` be a distinguished triangle, where
the third morphism is not zero. Then `X` is not a direct sum of its cohomology objects. So there is
no morphism `X ⟶ X⟦2⟧` as in Deligne's theorem, for any centre. -/
theorem isEmpty_splitting_of_distTriang [IsTriangulated C] {X : C} {f : M⟦(1 : ℤ)⟧ ⟶ X}
    {g : X ⟶ M} {x : M ⟶ M⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧} (hT : Triangle.mk f g x ∈ distTriang C)
    (hx : x ≠ 0) : t.bounded X ∧ IsEmpty (t.Splitting X) ∧
      ∀ (η : ShiftedHom X X (2 : ℤ)) (c : ℤ), ¬ t.IsLefschetz η c := by
  have h1 : t.IsLE (M⟦(1 : ℤ)⟧) (-1) := t.isLE_shift M 0 1 (-1) (by norm_num)
  have h2 : t.IsGE (M⟦(1 : ℤ)⟧) (-1) := t.isGE_shift M 0 1 (-1) (by norm_num)
  have hX : t.bounded X :=
    ⟨⟨-1, t.isGE₂ _ hT (-1) h2 (t.isGE_of_ge M (-1) 0)⟩,
      0, t.isLE₂ _ hT 0 (t.isLE_of_le (M⟦(1 : ℤ)⟧) (-1) 0) (inferInstanceAs (t.IsLE M 0))⟩
  have hs : IsEmpty (t.Splitting X) := ⟨fun s => hx <| by
    -- the inclusion of `H^0(X) ≅ M` is a section of `g`
    have h3 : IsIso ((t.coh 0).map g) :=
      t.isIso_coh_map_mor₂ _ hT (show (-1 : ℤ) < 0 by norm_num) h1
    have h4 : IsIso (s.ι 0 ≫ g) := by
      rw [← t.isIso_coh_map_iff (n := 0), Functor.map_comp]
      infer_instance
    have h5 : g ≫ x = 0 := comp_distTriang_mor_zero₂₃ _ hT
    rw [← cancel_epi (s.ι 0 ≫ g), Category.assoc, h5, comp_zero, comp_zero]⟩
  exact ⟨hX, hs, fun η c hη => hs.false (hη.nonempty_splitting hX).some⟩

variable [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ]

private theorem ad_pow_three {A : Type*} [Ring A] [Algebra ℚ A] {e : A} (he : e * e = 0) (z : A) :
    (LefschetzGrading.ad e ^ 3) z = 0 := by
  have h (w : A) : e * (e * w) = 0 := by rw [← mul_assoc, he, zero_mul]
  simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, LefschetzGrading.ad_apply, mul_sub,
    sub_mul, mul_assoc, he, h, mul_zero, sub_zero, zero_sub, mul_neg, neg_mul, neg_zero]

/-- The given decomposition of `M⟦2⟧ ⊞ M` is normalized for `η` if and only if `x = 0`. -/
theorem isNormalized_twoTermDecomposition_iff :
    (twoTermDecomposition (t := t) M).IsNormalized (twoTermHom M x y) ↔ x = 0 := by
  set D := twoTermDecomposition (t := t) M with hD
  set η := twoTermHom M x y with hη
  have h0 (n : ℤ) (h1 : n ≠ -2) (h2 : n ≠ 0) : D.idem n = 0 :=
    D.idem_eq_zero (by simp [hD, twoTermDecomposition, h1, h2])
  have hs (i : ℤ) : D.component η i = D.idem (-2 + 2 - i) * of η * D.idem (-2) +
      D.idem (0 + 2 - i) * of η * D.idem 0 := sum_pair (by norm_num)
  have he : D.component η 0 = D.idem 0 * of η * D.idem (-2) := by
    rw [hs, h0 (0 + 2 - 0) (by norm_num) (by norm_num)]
    simp
  have h02 : D.idem 0 * D.idem (-2) = 0 := D.idem_mul_of_ne (by norm_num)
  have h20 : D.idem (-2) * D.idem 0 = 0 := D.idem_mul_of_ne (by norm_num)
  have hee : D.component η 0 * D.component η 0 = 0 := by
    rw [he]
    simp only [mul_assoc]
    rw [← mul_assoc (D.idem (-2)) (D.idem 0), h20]
    simp
  -- the component `η_2`
  have h3 : D.component η 2 = D.idem 0 * of η * D.idem 0 := by
    have h4 : D.idem (-2 + 2 - 2) * of η * D.idem (-2) = 0 := by
      rw [D.idem_mul_of_mul_idem]
      exact (congrArg of ((congrArg (fun f => biprod.fst ≫ f ≫ biprod.inl⟦(2 : ℤ)⟧')
        (inl_twoTermHom_fst x y)).trans (by simp))).trans (map_zero _)
    rw [hs, h4, zero_add]
    norm_num
  have h5 : D.idem 0 * of η * D.idem 0 = of (biprod.snd ≫ x ≫ biprod.inr⟦(2 : ℤ)⟧') := by
    rw [D.idem_mul_of_mul_idem]
    exact congrArg (fun f => of (biprod.snd ≫ f ≫ biprod.inr⟦(2 : ℤ)⟧')) (inr_twoTermHom_snd x y)
  have h6 : LefschetzGrading.ad (D.component η 0) (D.component η 2) =
      -(D.idem 0 * of η * D.idem 0 * (D.idem 0 * of η * D.idem (-2))) := by
    rw [LefschetzGrading.ad_apply, he, h3, ← mul_assoc, ← mul_assoc, mul_assoc _ (D.idem (-2)), h20]
    simp
  constructor
  · intro H
    have h7 := H 2 (by norm_num)
    rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, h6, neg_eq_zero] at h7
    obtain ⟨g, -, -, hg, -⟩ := D.exists_inverse (a := -2) (b := 0) η
      (by
        change IsIso (biprod.inl ≫ twoTermHom M x y ≫ biprod.snd⟦(2 : ℤ)⟧')
        rw [inl_twoTermHom_snd]
        infer_instance)
    have h8 := congrArg (· * g) h7
    simp only [zero_mul] at h8
    rw [mul_assoc, hg, mul_assoc, D.idem_mul_self, h5] at h8
    have h9 : biprod.snd ≫ x ≫ biprod.inr⟦(2 : ℤ)⟧' = 0 := of_injective (h8.trans (map_zero _).symm)
    have h10 := congrArg (fun f : twoTerm M ⟶ (twoTerm M)⟦(2 : ℤ)⟧ =>
      biprod.inr ≫ f ≫ biprod.snd⟦(2 : ℤ)⟧') h9
    simpa [← Functor.map_comp] using h10
  · intro hx i hi
    have h7 (j : ℤ) (h1 : j ≠ 0) (h2 : j ≠ 2) (h3 : j ≠ 4) : D.component η j = 0 := by
      rw [hs, h0 (-2 + 2 - j) (by lia) (by lia), h0 (0 + 2 - j) (by lia) (by lia)]
      simp
    by_cases h2 : i = 2
    · subst h2
      rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, h6, h5, hx]
      simp
    by_cases h4 : i = 4
    · subst h4
      exact ad_pow_three hee _
    · rw [h7 i (by lia) (by lia) (by lia), map_zero]

/-- If `x : M ⟶ M⟦2⟧` is not zero, the object `X = M⟦2⟧ ⊞ M` with the morphism `η = !![0, y; 1, x]`
has a splitting that is not normalized. So `X` has at least two splittings, but only one of them is
normalized. -/
theorem existsUnique_isNormalized_twoTerm [IsTriangulated C] (hx : x ≠ 0)
    (hX : t.bounded (twoTerm M)) :
    (∃ s : t.Splitting (twoTerm M), ¬ s.IsNormalized hX (twoTermHom M x y)) ∧
      ∃! s : t.Splitting (twoTerm M), s.IsNormalized hX (twoTermHom M x y) :=
  ⟨⟨(twoTermDecomposition M).toSplitting, fun h => hx <|
    (isNormalized_twoTermDecomposition_iff x y).1
      ((DegreeDecomposition.isNormalized_toSplitting_iff hX).1 h)⟩,
    (isLefschetz_twoTermHom x y).existsUnique_isNormalized hX⟩

/-- The condition with the lowering element `f` of the `sl₂`-triple given by `η_0`: the difference
`η - η_0` commutes with `f` if and only if `x = 0`. -/
example [IsTriangulated C] :
    Commute ((twoTermDecomposition (t := t) M).lefschetzGrading (isLefschetz_twoTermHom x y)).f
      (of (twoTermHom M x y) - (twoTermDecomposition (t := t) M).component (twoTermHom M x y) 0) ↔
        x = 0 :=
  ((twoTermDecomposition M).isNormalized_iff_commute (isLefschetz_twoTermHom x y)).symm.trans
    (isNormalized_twoTermDecomposition_iff x y)

/-- Multiples of `η` have the same normalized splittings. -/
example (a : ℚˣ) :
    (twoTermDecomposition (t := t) M).IsNormalized ((a : ℚ) • twoTermHom M x y) ↔ x = 0 :=
  (DegreeDecomposition.isNormalized_units_smul_iff a).trans
    (isNormalized_twoTermDecomposition_iff x y)

/-- An automorphism of `M⟦2⟧ ⊞ M` that commutes with `η = !![0, y; 1, 0]` commutes with the
projections to the two summands: it is given by a diagonal matrix. -/
example [IsTriangulated C] (e : twoTerm M ≅ twoTerm M)
    (he : e.inv ≫ twoTermHom M 0 y ≫ e.hom⟦(2 : ℤ)⟧' = twoTermHom M 0 y) (n : ℤ) :
    e.inv ≫ ((twoTermDecomposition (t := t) M).π n ≫ (twoTermDecomposition (t := t) M).ι n) ≫
      e.hom = (twoTermDecomposition (t := t) M).π n ≫ (twoTermDecomposition (t := t) M).ι n := by
  have key (D : t.DegreeDecomposition (twoTerm M)) (h : D.IsNormalized (twoTermHom M 0 y)) :
      e.inv ≫ (D.π n ≫ D.ι n) ≫ e.hom = D.π n ≫ D.ι n := by
    have h1 := h.ofIso e
    rw [he] at h1
    have h2 : e.inv ≫ (D.π n ≫ D.ι n) ≫ e.hom = (e.inv ≫ D.π n) ≫ D.ι n ≫ e.hom := by
      simp only [Category.assoc]
    exact h2.trans (h1.π_comp_ι_eq (isLefschetz_twoTermHom 0 y) h n)
  exact key _ ((isNormalized_twoTermDecomposition_iff 0 y).2 rfl)

end TwoTerm

/-! ### A module with a self-extension of degree two -/

section SelfExtension

open Abelian

universe w

/-- Let `0 → M → P → M → 0` be exact, with `P` projective, and let the sequence be not split. Then
the square of its class in `Ext¹(M, M)` is not zero in `Ext²(M, M)`. -/
theorem extClass_comp_extClass_ne_zero {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
    {M P : A} [Projective P] {f : M ⟶ P} {g : P ⟶ M} (hfg : f ≫ g = 0)
    (hS : (ShortComplex.mk f g hfg).ShortExact) (h : ∀ r : P ⟶ M, f ≫ r ≠ 𝟙 M) :
    hS.extClass.comp hS.extClass (show 1 + 1 = 2 from rfl) ≠ 0 := by
  intro h1
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS M hS.extClass rfl h1
  have h2 : hS.extClass = 0 := by
    rw [← hx, Ext.eq_zero_of_projective x, Ext.comp_zero]
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ (𝟙 M)) (add_zero 1)
    (by rw [h2, Ext.zero_comp])
  obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective P M).2 y
  rw [Ext.mk₀_comp_mk₀] at hy
  exact h r ((Ext.mk₀_bijective M M).1 hy)

end SelfExtension

section DualNumbers

/-- The ideal generated by `ε` in the ring of dual numbers, as a module; it is isomorphic to the
residue field `ℚ`. -/
abbrev epsIdeal : Submodule ℚ[ε] ℚ[ε] := LinearMap.range (LinearMap.mulLeft ℚ[ε] ε)

private theorem mem_epsIdeal_iff {z : ℚ[ε]} : z ∈ epsIdeal ↔ ε * z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mulLeft_apply, ← mul_assoc, DualNumber.eps_mul_eps, zero_mul]
  · intro h
    have h1 : z.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd h
    exact ⟨TrivSqZeroExt.inl z.snd, by ext <;> simp [h1]⟩

/-- The residue field `ℚ` of the ring `ℚ[ε]` of dual numbers. -/
abbrev residue : ModuleCat.{0} ℚ[ε] := ModuleCat.of ℚ[ε] epsIdeal

private noncomputable abbrev toRing : residue ⟶ ModuleCat.of ℚ[ε] ℚ[ε] :=
  ModuleCat.ofHom epsIdeal.subtype

private noncomputable abbrev ofRing : ModuleCat.of ℚ[ε] ℚ[ε] ⟶ residue :=
  ModuleCat.ofHom (LinearMap.mulLeft ℚ[ε] (ε : ℚ[ε])).rangeRestrict

private theorem toRing_ofRing : toRing ≫ ofRing = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (mem_epsIdeal_iff.1 z.2))

private theorem shortExact : (ShortComplex.mk toRing ofRing toRing_ofRing).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun z =>
    ⟨fun h => ⟨⟨z, mem_epsIdeal_iff.2 (congrArg Subtype.val h)⟩, rfl⟩, by
      rintro ⟨w, rfl⟩
      exact Subtype.ext (mem_epsIdeal_iff.1 w.2)⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 (LinearMap.surjective_rangeRestrict _)

private theorem not_split (r : ModuleCat.of ℚ[ε] ℚ[ε] ⟶ residue) : toRing ≫ r ≠ 𝟙 residue := by
  intro h
  let e : epsIdeal := ⟨ε, 1, mul_one _⟩
  let w : epsIdeal := r.hom (1 : ℚ[ε])
  have h1 : r.hom (ε : ℚ[ε]) = e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) e
  have h2 : r.hom ((ε : ℚ[ε]) • (1 : ℚ[ε])) = (ε : ℚ[ε]) • w := map_smul _ _ _
  rw [smul_eq_mul, mul_one, h1] at h2
  have h3 : ε = ε * (w : ℚ[ε]) := congrArg Subtype.val h2
  rw [mem_epsIdeal_iff.1 w.2] at h3
  simpa using congrArg TrivSqZeroExt.snd h3

end DualNumbers

section Derived

open DerivedCategory Abelian

attribute [local instance] HasDerivedCategory.standard

local instance : HasExt.{0} (ModuleCat.{0} ℚ[ε]) := hasExt_of_enoughProjectives _

/-- The residue field `ℚ` of `ℚ[ε]`, placed in degree `0` in the derived category. -/
noncomputable abbrev residueComplex : DerivedCategory (ModuleCat.{0} ℚ[ε]) :=
  (singleFunctor (ModuleCat.{0} ℚ[ε]) 0).obj residue

/-- There is a morphism `ℚ ⟶ ℚ[2]` in the derived category of `ℚ[ε]` that is not zero. -/
theorem exists_hom_ne_zero : ∃ x : residueComplex ⟶ residueComplex⟦(2 : ℤ)⟧, x ≠ 0 := by
  have h := extClass_comp_extClass_ne_zero toRing_ofRing shortExact not_split
  exact ⟨Ext.homAddEquiv _, fun h' => h ((map_eq_zero_iff _ Ext.homAddEquiv.injective).1 h')⟩

/-- **Example.** In the derived category of the ring `ℚ[ε]` of dual numbers there are a bounded
object `X` and a morphism `η : X ⟶ X⟦2⟧` that satisfies the hypothesis of the relative hard
Lefschetz theorem, such that `X` has a splitting that is not normalized, and exactly one splitting
that is normalized. Here `X = ℚ[2] ⊞ ℚ` with the residue field `ℚ`. -/
theorem exists_isLefschetz_not_isNormalized :
    ∃ (X : DerivedCategory (ModuleCat.{0} ℚ[ε])) (hX : DerivedCategory.TStructure.t.bounded X)
      (η : ShiftedHom X X (2 : ℤ)), DerivedCategory.TStructure.t.IsLefschetz η (-1) ∧
        (∃ s : DerivedCategory.TStructure.t.Splitting X, ¬ s.IsNormalized hX η) ∧
          ∃! s : DerivedCategory.TStructure.t.Splitting X, s.IsNormalized hX η := by
  obtain ⟨x, hx⟩ := exists_hom_ne_zero
  have hX := (twoTermDecomposition (t := DerivedCategory.TStructure.t) residueComplex).bounded
  exact ⟨_, hX, twoTermHom residueComplex x 0, isLefschetz_twoTermHom x 0,
    existsUnique_isNormalized_twoTerm x 0 hx hX⟩

/-- **Example.** In the derived category of the ring `ℚ[ε]` there is a bounded object that is not a
direct sum of its cohomology objects; for this object no morphism `X ⟶ X⟦2⟧` satisfies the
hypothesis of Deligne's theorem. -/
theorem exists_isEmpty_splitting : ∃ X : DerivedCategory (ModuleCat.{0} ℚ[ε]),
    DerivedCategory.TStructure.t.bounded X ∧
      IsEmpty (DerivedCategory.TStructure.t.Splitting X) ∧
        ∀ (η : ShiftedHom X X (2 : ℤ)) (c : ℤ), ¬ DerivedCategory.TStructure.t.IsLefschetz η c := by
  obtain ⟨x, hx⟩ := exists_hom_ne_zero
  let e := (shiftFunctorAdd' (DerivedCategory (ModuleCat.{0} ℚ[ε])) (1 : ℤ) 1 2 rfl).app
    residueComplex
  have he : x ≫ e.hom ≠ 0 := fun h => hx <| by
    rw [← cancel_mono e.hom, h, zero_comp]
  obtain ⟨X, f, g, hT⟩ := distinguished_cocone_triangle₂ (x ≫ e.hom)
  exact ⟨X, isEmpty_splitting_of_distTriang hT he⟩

/-- For the morphism `η = !![0, y; 1, x]` of `ℚ[2] ⊞ ℚ` the powers `η ^ k` give isomorphisms
`H^{-1 - k} ⟶ H^{-1 + k}` of modules; for `k = 1` this is an isomorphism `ℚ ⟶ ℚ`. -/
example (x : residueComplex ⟶ residueComplex⟦(2 : ℤ)⟧)
    (y : residueComplex ⟶ residueComplex⟦(2 : ℤ)⟧⟦(2 : ℤ)⟧) (k : ℕ) :
    IsIso ((homologyFunctor (ModuleCat.{0} ℚ[ε]) 0).shiftMap
      ((twoTermHom residueComplex x y).pow k) (-1 - k) (-1 + k) (by ring)) :=
  (DerivedCategory.isLefschetz_iff_isIso_shiftMap _ _).1 (isLefschetz_twoTermHom x y) k

end Derived

/-! ### Exact functors -/

section ExactFunctor

open DerivedCategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B] (F : A ⥤ B) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem isLE_mapDerivedCategory (Y : DerivedCategory A) (n : ℤ)
    (_ : DerivedCategory.TStructure.t.IsLE Y n) :
    DerivedCategory.TStructure.t.IsLE (F.mapDerivedCategory.obj Y) (n + 0) := by
  rw [add_zero]
  exact isLE_mapDerivedCategory_obj F Y n

private theorem isGE_mapDerivedCategory (Y : DerivedCategory A) (n : ℤ)
    (_ : DerivedCategory.TStructure.t.IsGE Y n) :
    DerivedCategory.TStructure.t.IsGE (F.mapDerivedCategory.obj Y) (n + 0) := by
  rw [add_zero]
  exact isGE_mapDerivedCategory_obj F Y n

/-- **Example.** An exact functor `F : A ⥤ B` of abelian `ℚ`-linear categories preserves the
hypothesis of the relative hard Lefschetz theorem and the canonical splitting: the image of the
normalized splitting under the functor between the derived categories is the normalized one. -/
example [Linear ℚ A] [Linear ℚ B] {X : DerivedCategory A}
    (hX : DerivedCategory.TStructure.t.bounded X)
    {η : ShiftedHom X X (2 : ℤ)} {c : ℤ} (hη : DerivedCategory.TStructure.t.IsLefschetz η c)
    (s : DerivedCategory.TStructure.t.Splitting X) (hs : s.IsNormalized hX η)
    (s' : DerivedCategory.TStructure.t.Splitting (F.mapDerivedCategory.obj X)) :
    DerivedCategory.TStructure.t.IsLefschetz (η.map F.mapDerivedCategory) (c + 0) ∧
      (s'.IsNormalized (bounded_mapDerivedCategory_obj F hX) (η.map F.mapDerivedCategory) ↔
        s' = ((s.decomposition hX).map F.mapDerivedCategory 0 (isLE_mapDerivedCategory F)
          (isGE_mapDerivedCategory F)).toSplitting) := by
  refine ⟨hη.map hX _ 0 (isLE_mapDerivedCategory F) (isGE_mapDerivedCategory F), ?_, ?_⟩
  · exact hs.eq_map _ 0 (isLE_mapDerivedCategory F) (isGE_mapDerivedCategory F) _ hη
  · rintro rfl
    exact hs.map _ 0 (isLE_mapDerivedCategory F) (isGE_mapDerivedCategory F) _

end ExactFunctor

end SplittingExamples
