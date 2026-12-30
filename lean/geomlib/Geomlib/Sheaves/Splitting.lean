/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice

/-!
# Splittings of an object of a triangulated category

Let `C` be a triangulated category with a t-structure `t`. We write `H^n(X)` for the cohomology
object `τ_{≥ n} τ_{≤ n} X`, placed in degree `n`. A splitting of `X` consists of sections of the
projections `τ_{≤ n} X ⟶ H^n(X)`; for a bounded object this is a decomposition `X ≅ ⨁ n, H^n(X)`
that induces the identity on the cohomology objects.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.coh n`: the functor `X ↦ H^n(X)`.
* `CategoryTheory.Triangulated.TStructure.homLE n Y X`: the morphisms `Y ⟶ X` that factor through
  `τ_{≤ n} X`.
* `CategoryTheory.Triangulated.TStructure.Splitting X`: a splitting; `Splitting.ι n` is the
  inclusion `H^n(X) ⟶ X`.
* `CategoryTheory.Triangulated.TStructure.DegreeDecomposition X`: a decomposition of `X` as a finite
  direct sum of objects in one degree, with its images under isomorphisms
  (`DegreeDecomposition.ofIso`) and functors (`DegreeDecomposition.map`).

## Main results

* `CategoryTheory.Triangulated.TStructure.isIso_coh_map_iff`: a morphism between objects in degree
  `n` is an isomorphism if and only if it induces an isomorphism on `H^n`.
* `CategoryTheory.Triangulated.TStructure.nonempty_splitting_iff`: an object is bounded and has a
  splitting if and only if it is a finite direct sum of objects in one degree. The two directions
  are `Splitting.decomposition` and `DegreeDecomposition.toSplitting`.
* `CategoryTheory.Triangulated.TStructure.Splitting.ι_sub_ι_mem`,
  `CategoryTheory.Triangulated.TStructure.Splitting.ofSubMem`: two splittings differ by morphisms
  `H^n(X) ⟶ X` that factor through `τ_{≤ n - 1} X`, and all these morphisms occur.
* `CategoryTheory.Triangulated.TStructure.Splitting.coh_map_ι`: the map that the inclusion
  `H^n(X) ⟶ X` of a splitting induces on `H^n` does not depend on the splitting.
* `CategoryTheory.Triangulated.TStructure.DegreeDecomposition.mem_homLE_iff`: the morphisms that
  factor through `τ_{≤ n} X` are those without components in the degrees `> n`.

## References

* A. A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Astérisque 100, 1982, section 1.3
-/

open CategoryTheory Limits Pretriangulated Triangulated

universe v v' u u'

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-! ### Cohomology objects -/

/-- The cohomology object `H^n(X)`, placed in degree `n`, as an object of the triangulated category:
`τ_{≥ n} τ_{≤ n} X`. -/
noncomputable abbrev coh (n : ℤ) : C ⥤ C := t.truncGELE n n

/-- The projection `τ_{≤ n} X ⟶ H^n(X)`. -/
noncomputable def cohπ (n : ℤ) : t.truncLE n ⟶ t.coh n :=
  Functor.whiskerLeft (t.truncLE n) (t.truncGEπ n)

theorem cohπ_app (n : ℤ) (X : C) :
    (t.cohπ n).app X = (t.truncGEπ n).app ((t.truncLE n).obj X) := rfl

/-- A morphism `Y ⟶ τ_{≤ n} X` that vanishes in `H^n(X)` factors through `τ_{≤ n - 1} X`. -/
theorem exists_eq_comp_of_comp_cohπ_eq_zero {n m : ℤ} (hm : m + 1 = n) {X Y : C}
    (f : Y ⟶ (t.truncLE n).obj X) (hf : f ≫ (t.cohπ n).app X = 0) :
    ∃ g : Y ⟶ (t.truncLE m).obj X, f ≫ (t.truncLEι n).app X = g ≫ (t.truncLEι m).app X := by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _
    (t.triangleLEGE_distinguished m n hm ((t.truncLE n).obj X)) f hf
  refine ⟨g ≫ (t.truncLE m).map ((t.truncLEι n).app X), ?_⟩
  have h := (t.truncLEι m).naturality ((t.truncLEι n).app X)
  change f = g ≫ (t.truncLEι m).app _ at hg
  rw [hg, Category.assoc, Category.assoc]
  exact congrArg (g ≫ ·) h.symm

variable {t} in
theorem natTransTruncLEOfLE_cohπ {m n : ℤ} (h : m < n) (X : C) :
    (t.natTransTruncLEOfLE m n h.le).app X ≫ (t.cohπ n).app X = 0 := by
  have : t.IsGE ((t.coh n).obj X) n := inferInstance
  exact t.zero _ m n

section IsTriangulated

variable [IsTriangulated C]

instance (n : ℤ) (X : C) : t.IsLE ((t.coh n).obj X) n := inferInstance

omit [IsTriangulated C] in
theorem isZero_coh_of_isGE {n m : ℤ} (h : n < m) (X : C) [t.IsGE X m] :
    IsZero ((t.coh n).obj X) := by
  have := t.isGE_of_ge X (n + 1) m
  have h1 : IsZero ((t.truncLE n).obj X) := t.isZero_truncLE_obj_of_isGE n (n + 1) rfl X
  exact (t.truncGE n).map_isZero h1

omit [IsTriangulated C] in
theorem isZero_coh_of_isLE {n m : ℤ} (h : m < n) (X : C) [t.IsLE X m] :
    IsZero ((t.coh n).obj X) := by
  have : t.IsLE ((t.truncLE n).obj X) m := inferInstance
  have := t.isLE_of_le ((t.truncLE n).obj X) m (n - 1)
  exact t.isZero_truncGE_obj_of_isLE (n - 1) n (by lia) _

/-- If the cone of `X ⟶ Y` has degrees `> n`, then `H^n(X) ⟶ H^n(Y)` is an isomorphism. -/
theorem isIso_coh_map_mor₁ (T : Triangle C) (hT : T ∈ distTriang C) {n m : ℤ} (h : n < m)
    (h₃ : t.IsGE T.obj₃ m) : IsIso ((t.coh n).map T.mor₁) := by
  have := t.isGE_of_ge T.obj₃ (n + 1) m
  have h1 : IsIso ((t.truncLE n).map T.mor₁) :=
    t.isIso₁_truncLE_map_of_isGE T hT n (n + 1) rfl inferInstance
  dsimp only [coh, truncGELE, Functor.comp_map]
  infer_instance

/-- If the fibre of `Y ⟶ Z` has degrees `< n`, then `H^n(Y) ⟶ H^n(Z)` is an isomorphism. -/
theorem isIso_coh_map_mor₂ (T : Triangle C) (hT : T ∈ distTriang C) {n m : ℤ} (h : m < n)
    (h₁ : t.IsLE T.obj₁ m) : IsIso ((t.coh n).map T.mor₂) := by
  have := t.isLE_of_le T.obj₁ m (n - 1)
  have h1 : IsIso ((t.truncGE n).map T.mor₂) :=
    t.isIso₂_truncGE_map_of_isLE T hT (n - 1) n (by lia) inferInstance
  have h2 : IsIso ((t.truncLEGE n n).map T.mor₂) := by
    dsimp only [truncLEGE, Functor.comp_map]
    infer_instance
  exact (NatIso.isIso_map_iff (t.truncGELEIsoLEGE n n) T.mor₂).2 h2

theorem isIso_coh_map_truncLEι {n m : ℤ} (h : n ≤ m) (X : C) :
    IsIso ((t.coh n).map ((t.truncLEι m).app X)) :=
  t.isIso_coh_map_mor₁ _ (t.triangleLEGT_distinguished m X) (show n < m + 1 by lia)
    (by dsimp; infer_instance)

theorem isIso_coh_map_truncGEπ {n m : ℤ} (h : m ≤ n) (X : C) :
    IsIso ((t.coh n).map ((t.truncGEπ m).app X)) :=
  t.isIso_coh_map_mor₂ _ (t.triangleLEGE_distinguished (m - 1) m (by lia) X)
    (show m - 1 < n by lia) (by dsimp; infer_instance)

instance (n : ℤ) (X : C) : IsIso ((t.coh n).map ((t.cohπ n).app X)) :=
  t.isIso_coh_map_truncGEπ le_rfl _

instance (n : ℤ) (X : C) [t.IsGE X n] : IsIso ((t.cohπ n).app X) := by
  rw [cohπ_app, ← t.isGE_iff_isIso_truncGEπ_app]
  infer_instance

/-- For objects in degree `n` the functor `H^n` reflects and preserves isomorphisms. -/
theorem isIso_coh_map_iff {n : ℤ} {X Y : C} [t.IsLE X n] [t.IsGE X n] [t.IsLE Y n] [t.IsGE Y n]
    (f : X ⟶ Y) : IsIso ((t.coh n).map f) ↔ IsIso f := by
  have h1 := (t.cohπ n).naturality f
  have h2 := (t.truncLEι n).naturality f
  have h3 : IsIso ((t.coh n).map f) ↔ IsIso ((t.truncLE n).map f) := by
    rw [← isIso_comp_left_iff ((t.cohπ n).app X), ← h1, isIso_comp_right_iff]
  have h4 : IsIso ((t.truncLE n).map f) ↔ IsIso f := by
    rw [← isIso_comp_right_iff _ ((t.truncLEι n).app Y), h2, isIso_comp_left_iff]; rfl
  exact h3.trans h4

omit [IsTriangulated C] in
private theorem isIso_coh_map_of_units_smul {n : ℤ} {X Y : C} (f : X ⟶ Y) (ε : ℤˣ)
    (h : IsIso ((t.coh n).map (ε • f))) : IsIso ((t.coh n).map f) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rwa [one_smul] at h
  · rw [Units.neg_smul, one_smul, Functor.map_neg] at h
    exact ⟨-inv (-(t.coh n).map f),
      by rw [Preadditive.comp_neg, ← Preadditive.neg_comp, IsIso.hom_inv_id],
      by rw [Preadditive.neg_comp, ← Preadditive.comp_neg, IsIso.inv_hom_id]⟩

private theorem isIso_coh_map_shift_mor₁ (T : Triangle C) (hT : T ∈ distTriang C) {n m k : ℤ}
    (h : n + k < m) (h₃ : t.IsGE T.obj₃ m) : IsIso ((t.coh n).map (T.mor₁⟦k⟧')) :=
  t.isIso_coh_map_of_units_smul _ _ (t.isIso_coh_map_mor₁ _ (Triangle.shift_distinguished T hT k)
    (show n < m - k by lia) (t.isGE_shift T.obj₃ m k (m - k) (by lia)))

private theorem isIso_coh_map_shift_mor₂ (T : Triangle C) (hT : T ∈ distTriang C) {n m k : ℤ}
    (h : m < n + k) (h₁ : t.IsLE T.obj₁ m) : IsIso ((t.coh n).map (T.mor₂⟦k⟧')) :=
  t.isIso_coh_map_of_units_smul _ _ (t.isIso_coh_map_mor₂ _ (Triangle.shift_distinguished T hT k)
    (show m - k < n by lia) (t.isLE_shift T.obj₁ m k (m - k) (by lia)))

/-- `H^n` and the shift: `H^n(f⟦k⟧)` is an isomorphism if and only if `H^{n + k}(f)` is one. -/
theorem isIso_coh_map_shift_iff {n k m : ℤ} (h : n + k = m) {X Y : C} (f : X ⟶ Y) :
    IsIso ((t.coh n).map (f⟦k⟧')) ↔ IsIso ((t.coh m).map f) := by
  have h1 (X : C) : IsIso ((t.coh n).map (((t.truncLEι m).app X)⟦k⟧')) :=
    t.isIso_coh_map_shift_mor₁ _ (t.triangleLEGT_distinguished m X) (show n + k < m + 1 by lia)
      (by dsimp; infer_instance)
  have h2 (X : C) : IsIso ((t.coh n).map (((t.cohπ m).app X)⟦k⟧')) :=
    t.isIso_coh_map_shift_mor₂ _
      (t.triangleLEGE_distinguished (m - 1) m (by lia) ((t.truncLE m).obj X))
      (show m - 1 < n + k by lia) (by dsimp; infer_instance)
  have hLE (X : C) : t.IsLE (((t.coh m).obj X)⟦k⟧) n := t.isLE_shift _ m k n (by lia)
  have hGE (X : C) : t.IsGE (((t.coh m).obj X)⟦k⟧) n := t.isGE_shift _ m k n (by lia)
  have e1 : IsIso ((t.coh n).map (f⟦k⟧')) ↔
      IsIso ((t.coh n).map (((t.truncLE m).map f)⟦k⟧')) := by
    rw [← isIso_comp_left_iff ((t.coh n).map (((t.truncLEι m).app X)⟦k⟧')), ← Functor.map_comp,
      ← Functor.map_comp, ← isIso_comp_right_iff _ ((t.coh n).map (((t.truncLEι m).app Y)⟦k⟧')),
      ← Functor.map_comp, ← Functor.map_comp, (t.truncLEι m).naturality f]
    rfl
  have e2 : IsIso ((t.coh n).map (((t.truncLE m).map f)⟦k⟧')) ↔
      IsIso ((t.coh n).map (((t.coh m).map f)⟦k⟧')) := by
    rw [← isIso_comp_right_iff _ ((t.coh n).map (((t.cohπ m).app Y)⟦k⟧')), ← Functor.map_comp,
      ← Functor.map_comp, (t.cohπ m).naturality f, Functor.map_comp, Functor.map_comp,
      isIso_comp_left_iff]
  rw [e1, e2, t.isIso_coh_map_iff]
  exact ⟨fun _ => isIso_of_reflects_iso _ (shiftFunctor C k), fun _ => inferInstance⟩

/-- Let `Y` be in degree `n`. A morphism `Y ⟶ X` induces an isomorphism `H^n(Y) ⟶ H^n(X)` if and
only if the composition of its lift to `τ_{≤ n} X` with the projection to `H^n(X)` is an
isomorphism. -/
theorem isIso_coh_map_iff_liftTruncLE {n : ℤ} {X Y : C} [t.IsLE Y n] [t.IsGE Y n] (f : Y ⟶ X) :
    IsIso ((t.coh n).map f) ↔ IsIso (t.liftTruncLE f n ≫ (t.cohπ n).app X) := by
  have := t.isIso_coh_map_truncLEι le_rfl X (n := n)
  rw [← t.isIso_coh_map_iff (n := n) (t.liftTruncLE f n ≫ _), Functor.map_comp,
    isIso_comp_right_iff,
    ← isIso_comp_right_iff ((t.coh n).map (t.liftTruncLE f n))
      ((t.coh n).map ((t.truncLEι n).app X)),
    ← Functor.map_comp, liftTruncLE_ι]

end IsTriangulated

/-! ### The filtration of the groups of morphisms -/

/-- The subgroup of the morphisms `Y ⟶ X` that factor through `τ_{≤ n} X`. -/
noncomputable def homLE (n : ℤ) (Y X : C) : AddSubgroup (Y ⟶ X) :=
  (Preadditive.rightComp Y ((t.truncLEι n).app X)).range

variable {t} {n m : ℤ} {X Y Z : C}

theorem mem_homLE {f : Y ⟶ X} : f ∈ t.homLE n Y X ↔ ∃ g, g ≫ (t.truncLEι n).app X = f := Iff.rfl

theorem homLE_mono (h : m ≤ n) : t.homLE m Y X ≤ t.homLE n Y X := by
  rintro _ ⟨g, rfl⟩
  exact ⟨g ≫ (t.natTransTruncLEOfLE m n h).app X, by simp [Preadditive.rightComp]⟩

theorem comp_mem_homLE (g : Z ⟶ Y) {f : Y ⟶ X} (hf : f ∈ t.homLE n Y X) :
    g ≫ f ∈ t.homLE n Z X := by
  obtain ⟨h, rfl⟩ := mem_homLE.1 hf
  exact mem_homLE.2 ⟨g ≫ h, Category.assoc _ _ _⟩

theorem mem_homLE_of_isLE [t.IsLE Y n] (f : Y ⟶ X) : f ∈ t.homLE n Y X :=
  mem_homLE.2 ⟨t.liftTruncLE f n, t.liftTruncLE_ι f n⟩

theorem mem_homLE_of_isLE' [t.IsLE X n] (f : Y ⟶ X) : f ∈ t.homLE n Y X :=
  mem_homLE.2 ⟨f ≫ inv ((t.truncLEι n).app X), by simp⟩

/-- A morphism that factors through `τ_{≤ m} X` vanishes after a composition with a morphism to an
object of degrees `> m`. -/
theorem comp_eq_zero_of_mem_homLE {f : Y ⟶ X} (hf : f ∈ t.homLE m Y X) (g : X ⟶ Z) (h : m < n)
    [t.IsGE Z n] : f ≫ g = 0 := by
  obtain ⟨f, rfl⟩ := mem_homLE.1 hf
  rw [Category.assoc, t.zero ((t.truncLEι m).app X ≫ g) m n, comp_zero]

theorem homLE_eq_bot [t.IsGE X n] (h : m < n) : t.homLE m Y X = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun f hf => ?_
  rw [← Category.comp_id f]
  exact comp_eq_zero_of_mem_homLE hf (𝟙 X) h

/-! ### Splittings -/

variable (t) in
/-- A **splitting** of `X`: a section of the projection `τ_{≤ n} X ⟶ H^n(X)` for every `n`. For a
bounded object `X` this is the same as an isomorphism `⨁ n, H^n(X) ≅ X` that induces the identity
on the cohomology objects, see `Splitting.decomposition`, `DegreeDecomposition.isoBiproduct`,
`Splitting.coh_map_ι` and `Splitting.toSplitting_decomposition`. -/
@[ext]
structure Splitting (X : C) where
  /-- The section. -/
  σ (n : ℤ) : (t.coh n).obj X ⟶ (t.truncLE n).obj X
  σ_π (n : ℤ) : σ n ≫ (t.cohπ n).app X = 𝟙 _

namespace Splitting

variable (s s' : t.Splitting X)

/-- The inclusion of the summand `H^n(X)`. -/
noncomputable def ι (n : ℤ) : (t.coh n).obj X ⟶ X := s.σ n ≫ (t.truncLEι n).app X

theorem ι_mem (n : ℤ) : s.ι n ∈ t.homLE n _ X := mem_homLE.2 ⟨s.σ n, rfl⟩

/-- Two splittings differ by morphisms that lower the degree. -/
theorem ι_sub_ι_mem (h : m + 1 = n) : s'.ι n - s.ι n ∈ t.homLE m _ X := by
  obtain ⟨g, hg⟩ := t.exists_eq_comp_of_comp_cohπ_eq_zero h (s'.σ n - s.σ n)
    (by rw [Preadditive.sub_comp, s.σ_π, s'.σ_π, sub_self])
  exact mem_homLE.2 ⟨g, by rw [← hg, Preadditive.sub_comp]; rfl⟩

/-- The inclusions of the higher truncations are monomorphisms if `X` has a splitting. -/
theorem mono_truncLEι (s : t.Splitting X) [IsTriangulated C] {b : ℤ} [t.IsLE X b] (n : ℤ) :
    Mono ((t.truncLEι n).app X) := by
  rcases le_total b n with h | h
  · have := t.isLE_of_le X b n
    infer_instance
  · induction n, h using Int.leInductionDown with
    | base => infer_instance
    | pred n _ ih =>
      have hT := t.triangleLEGE_distinguished (n - 1) n (by lia) ((t.truncLE n).obj X)
      have h0 : Epi ((t.cohπ n).app X) := (SplitEpi.mk (s.σ n) (s.σ_π n)).epi
      have h1 := Triangle.mono₁ _ hT (Triangle.mor₃_eq_zero_of_epi₂ _ hT h0)
      replace h1 : Mono ((t.truncLEι (n - 1)).app ((t.truncLE n).obj X)) := h1
      have h2 := t.isIso_truncLE_map_truncLEι_app (n - 1) n (by lia) X
      have h3 := (t.truncLEι (n - 1)).naturality ((t.truncLEι n).app X)
      have h4 : (t.truncLEι (n - 1)).app X = inv ((t.truncLE (n - 1)).map ((t.truncLEι n).app X)) ≫
          (t.truncLEι (n - 1)).app _ ≫ (t.truncLEι n).app X := by
        rw [IsIso.eq_inv_comp]; exact h3
      rw [h4]
      infer_instance

/-- Every morphism to an object with a splitting is a sum of morphisms to the summands. -/
theorem exists_eq_sum_of_mem (s : t.Splitting X) {a : ℤ} [t.IsGE X a] (f : Y ⟶ X)
    (hf : f ∈ t.homLE n Y X) :
    ∃ g : ∀ j, Y ⟶ (t.coh j).obj X, f = ∑ j ∈ Finset.Icc a n, g j ≫ s.ι j := by
  rcases lt_or_ge n a with hn | hn
  · rw [homLE_eq_bot hn, AddSubgroup.mem_bot] at hf
    exact ⟨fun _ => 0, by simp [hf]⟩
  replace hn : a - 1 ≤ n := by lia
  induction n, hn using Int.leInduction generalizing f with
  | base =>
    rw [homLE_eq_bot (by lia : a - 1 < a), AddSubgroup.mem_bot] at hf
    exact ⟨fun _ => 0, by simp [hf]⟩
  | succ n hn ih =>
    obtain ⟨h, rfl⟩ := mem_homLE.1 hf
    obtain ⟨u, hu⟩ := t.exists_eq_comp_of_comp_cohπ_eq_zero rfl
      (h - (h ≫ (t.cohπ (n + 1)).app X) ≫ s.σ (n + 1))
      (by rw [Preadditive.sub_comp, Category.assoc, s.σ_π, Category.comp_id, sub_self])
    obtain ⟨g, hg⟩ := ih _ (mem_homLE.2 ⟨u, rfl⟩)
    refine ⟨Function.update g (n + 1) (h ≫ (t.cohπ (n + 1)).app X), ?_⟩
    have h1 : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [h1, Finset.sum_insert (by simp), Function.update_self,
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (by simp at hj; lia)], ← hg, ← hu, Preadditive.sub_comp, ι]
    simp

/-- The components of such a sum are determined by the morphism. -/
theorem eq_zero_of_sum_eq_zero (s : t.Splitting X) [IsTriangulated C] {b : ℤ} [t.IsLE X b]
    (S : Finset ℤ) (g : ∀ j, Y ⟶ (t.coh j).obj X) (hg : ∑ j ∈ S, g j ≫ s.ι j = 0) :
    ∀ j ∈ S, g j = 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hS ih =>
    rw [Finset.sum_insert fun h => (hS m h).false] at hg
    have h1 : g m ≫ s.ι m ∈ t.homLE (m - 1) Y X := by
      rw [eq_neg_of_add_eq_zero_left hg]
      exact neg_mem (sum_mem fun j hj => comp_mem_homLE _
        (homLE_mono (by have := hS j hj; lia) (s.ι_mem j)))
    obtain ⟨h, hh⟩ := mem_homLE.1 h1
    have := s.mono_truncLEι (b := b) m
    have h2 : g m ≫ s.σ m = h ≫ (t.natTransTruncLEOfLE (m - 1) m (by lia)).app X := by
      rw [← cancel_mono ((t.truncLEι m).app X), Category.assoc, Category.assoc,
        natTransTruncLEOfLE_ι_app, hh, ι]
    have h3 : g m = 0 := by
      rw [← Category.comp_id (g m), ← s.σ_π m, ← Category.assoc, h2, Category.assoc,
        natTransTruncLEOfLE_cohπ (by lia), comp_zero]
    rw [h3, zero_comp, zero_add] at hg
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h3
    · exact ih hg j hj

end Splitting

/-! ### Decompositions into objects in one degree -/

variable (t) in
/-- A **decomposition** of `X` as a finite direct sum of objects `obj n` in degree `n`. -/
structure DegreeDecomposition (X : C) where
  /-- The summands. -/
  obj : ℤ → C
  /-- The inclusions. -/
  ι (n : ℤ) : obj n ⟶ X
  /-- The projections. -/
  π (n : ℤ) : X ⟶ obj n
  /-- A finite set that contains the degrees of all summands that are not zero. -/
  support : Finset ℤ
  isLE (n : ℤ) : t.IsLE (obj n) n
  isGE (n : ℤ) : t.IsGE (obj n) n
  ι_π (n : ℤ) : ι n ≫ π n = 𝟙 (obj n)
  ι_π_of_ne {n m : ℤ} (h : n ≠ m) : ι n ≫ π m = 0
  sum_π_ι : ∑ n ∈ support, π n ≫ ι n = 𝟙 X

namespace DegreeDecomposition

attribute [instance] isLE isGE

variable (D D' : t.DegreeDecomposition X)

theorem eq_sum (f : Y ⟶ X) : f = ∑ n ∈ D.support, (f ≫ D.π n) ≫ D.ι n := by
  simp only [Category.assoc, ← Preadditive.comp_sum, D.sum_π_ι, Category.comp_id]

theorem π_eq_zero {n : ℤ} (h : n ∉ D.support) : D.π n = 0 := by
  rw [← Category.id_comp (D.π n), ← D.sum_π_ι, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun m hm => by
    rw [Category.assoc, D.ι_π_of_ne (by rintro rfl; exact h hm), comp_zero]

theorem ι_eq_zero {n : ℤ} (h : n ∉ D.support) : D.ι n = 0 := by
  rw [D.eq_sum (D.ι n)]
  exact Finset.sum_eq_zero fun m hm => by
    rw [D.ι_π_of_ne (by rintro rfl; exact h hm), zero_comp]

/-- Two decompositions whose inclusions differ by isomorphisms of the summands have the same
idempotents. -/
theorem π_comp_ι_eq {D D' : t.DegreeDecomposition X} {n : ℤ} (κ : ∀ n, D.obj n ≅ D'.obj n)
    (h : ∀ n, D.ι n = (κ n).hom ≫ D'.ι n) : D.π n ≫ D.ι n = D'.π n ≫ D'.ι n := by
  have h1 : D.π n = D'.π n ≫ (κ n).inv := by
    have h2 (m : ℤ) : D'.ι m = (κ m).inv ≫ D.ι m := by rw [h, Iso.inv_hom_id_assoc]
    rw [← Category.id_comp (D.π n), ← D'.sum_π_ι, Preadditive.sum_comp]
    by_cases hn : n ∈ D'.support
    · rw [Finset.sum_eq_single_of_mem n hn fun m _ hm => by
        rw [h2, Category.assoc, Category.assoc, D.ι_π_of_ne hm, comp_zero, comp_zero],
        h2, Category.assoc, Category.assoc, D.ι_π, Category.comp_id]
    · rw [D'.π_eq_zero hn, zero_comp]
      exact Finset.sum_eq_zero fun m hm => by
        rw [h2, Category.assoc, Category.assoc, D.ι_π_of_ne (by rintro rfl; exact hn hm),
          comp_zero, comp_zero]
  rw [h1, h, Category.assoc, Iso.inv_hom_id_assoc]

/-- The morphisms that factor through `τ_{≤ n} X` are those without components in the degrees
`> n`. So the image of `Hom(Y, τ_{≤ n} X)` in `Hom(Y, X)` can be read off from any decomposition. -/
theorem mem_homLE_iff (f : Y ⟶ X) : f ∈ t.homLE n Y X ↔ ∀ m, n < m → f ≫ D.π m = 0 := by
  refine ⟨fun hf m hm => comp_eq_zero_of_mem_homLE hf _ hm, fun h => ?_⟩
  rw [D.eq_sum f]
  refine sum_mem fun m _ => ?_
  rcases le_or_gt m n with hm | hm
  · exact comp_mem_homLE _ (homLE_mono hm (mem_homLE_of_isLE _))
  · rw [h m hm, zero_comp]
    exact zero_mem _

variable [IsTriangulated C]

omit [IsTriangulated C] in
theorem coh_map_π_comp_ι (n : ℤ) : (t.coh n).map (D.π n ≫ D.ι n) = 𝟙 _ := by
  have h (m : ℤ) (hm : m ≠ n) : (t.coh n).map (D.π m ≫ D.ι m) = 0 := by
    have : IsZero ((t.coh n).obj (D.obj m)) := by
      rcases lt_or_gt_of_ne hm with hm | hm
      · exact t.isZero_coh_of_isLE hm _
      · exact t.isZero_coh_of_isGE hm _
    rw [Functor.map_comp, this.eq_of_tgt ((t.coh n).map (D.π m)) 0, zero_comp]
  rw [← (t.coh n).map_id X, ← D.sum_π_ι, Functor.map_sum]
  by_cases hn : n ∈ D.support
  · exact (Finset.sum_eq_single_of_mem n hn fun m _ hm => h m hm).symm
  · rw [D.π_eq_zero hn, zero_comp, Functor.map_zero]
    exact (Finset.sum_eq_zero fun m hm => h m (by rintro rfl; exact hn hm)).symm

/-- The inclusion of the summand of degree `n` is an isomorphism on `H^n`. -/
instance isIso_coh_map_ι (n : ℤ) : IsIso ((t.coh n).map (D.ι n)) :=
  ⟨(t.coh n).map (D.π n), by rw [← Functor.map_comp, D.ι_π, Functor.map_id],
    by rw [← Functor.map_comp, D.coh_map_π_comp_ι]⟩

/-- The projection to the summand of degree `n` is an isomorphism on `H^n`. -/
instance isIso_coh_map_π (n : ℤ) : IsIso ((t.coh n).map (D.π n)) :=
  ⟨(t.coh n).map (D.ι n), by rw [← Functor.map_comp, D.coh_map_π_comp_ι],
    by rw [← Functor.map_comp, D.ι_π, Functor.map_id]⟩

end DegreeDecomposition

/-! ### Splittings and decompositions -/

namespace Splitting

variable [IsTriangulated C]

/-- Morphisms `j n : Y n ⟶ X` of objects in degree `n` that are isomorphisms on `H^n` give a
splitting. -/
noncomputable def ofMaps (Y : ℤ → C) (j : ∀ n, Y n ⟶ X) (hLE : ∀ n, t.IsLE (Y n) n)
    (hGE : ∀ n, t.IsGE (Y n) n) (hj : ∀ n, IsIso ((t.coh n).map (j n))) : t.Splitting X where
  σ n := haveI := (t.isIso_coh_map_iff_liftTruncLE (j n)).1 (hj n)
    inv (t.liftTruncLE (j n) n ≫ (t.cohπ n).app X) ≫ t.liftTruncLE (j n) n
  σ_π n := by simp

theorem exists_ι_ofMaps {Y : ℤ → C} {j : ∀ n, Y n ⟶ X} (hLE : ∀ n, t.IsLE (Y n) n)
    (hGE : ∀ n, t.IsGE (Y n) n) (hj : ∀ n, IsIso ((t.coh n).map (j n))) (n : ℤ) :
    ∃ κ : (t.coh n).obj X ≅ Y n, (ofMaps Y j hLE hGE hj).ι n = κ.hom ≫ j n := by
  have := (t.isIso_coh_map_iff_liftTruncLE (j n)).1 (hj n)
  exact ⟨(asIso (t.liftTruncLE (j n) n ≫ (t.cohπ n).app X)).symm, by simp [ofMaps, ι]⟩

variable (s : t.Splitting X)

/-- **A splitting induces the identity on the cohomology.** The inclusion `H^n(X) ⟶ X` induces on
`H^n` the canonical isomorphism `H^n(H^n(X)) ≅ H^n(τ_{≤ n} X) ≅ H^n(X)`, in which the splitting does
not occur. -/
theorem coh_map_ι (n : ℤ) : (t.coh n).map (s.ι n) =
    inv ((t.coh n).map ((t.cohπ n).app X)) ≫ (t.coh n).map ((t.truncLEι n).app X) := by
  have h : (t.coh n).map ((t.cohπ n).app X) ≫ (t.coh n).map (s.σ n) = 𝟙 _ := by
    rw [← cancel_mono ((t.coh n).map ((t.cohπ n).app X)), Category.assoc, ← Functor.map_comp, s.σ_π,
      Functor.map_id, Category.comp_id, Category.id_comp]
  rw [IsIso.eq_inv_comp, ι, Functor.map_comp, ← Category.assoc, h, Category.id_comp]

/-- The inclusion of `H^n(X)` is an isomorphism on `H^n`. -/
instance isIso_coh_map_ι (n : ℤ) : IsIso ((t.coh n).map (s.ι n)) := by
  have := t.isIso_coh_map_truncLEι le_rfl X (n := n)
  rw [s.coh_map_ι]
  infer_instance

private theorem exists_π (hX : t.bounded X) :
    ∃ (S : Finset ℤ) (p : ∀ n, X ⟶ (t.coh n).obj X), (∀ n, s.ι n ≫ p n = 𝟙 _) ∧
      (∀ n m, n ≠ m → s.ι n ≫ p m = 0) ∧ ∑ n ∈ S, p n ≫ s.ι n = 𝟙 X := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hX
  obtain ⟨p, hp⟩ := s.exists_eq_sum_of_mem (a := a) (n := b) (𝟙 X) (mem_homLE_of_isLE' _)
  have h0 {n : ℤ} (hn : n ∉ Finset.Icc a b) : IsZero ((t.coh n).obj X) := by
    rcases lt_or_ge n a with h | h
    · exact t.isZero_coh_of_isGE h X
    · exact t.isZero_coh_of_isLE (by simp at hn; lia : b < n) X
  have h1 (n m : ℤ) : s.ι n ≫ p m = Pi.single (M := fun j => (t.coh n).obj X ⟶ (t.coh j).obj X) n
      (𝟙 _) m := by
    by_cases hn : n ∈ Finset.Icc a b
    · by_cases hm : m ∈ Finset.Icc a b
      · refine sub_eq_zero.1 (s.eq_zero_of_sum_eq_zero (b := b) (Finset.Icc a b)
          (fun m => s.ι n ≫ p m - Pi.single
            (M := fun j => (t.coh n).obj X ⟶ (t.coh j).obj X) n (𝟙 _) m) ?_ m hm)
        simp only [Preadditive.sub_comp, Finset.sum_sub_distrib, Category.assoc]
        rw [← Preadditive.comp_sum, ← hp, Finset.sum_eq_single_of_mem n hn fun m _ hm => by
          rw [Pi.single_eq_of_ne hm, zero_comp], Pi.single_eq_same]
        simp
      · exact (h0 hm).eq_of_tgt _ _
    · exact (h0 hn).eq_of_src _ _
  exact ⟨Finset.Icc a b, p, fun n => by rw [h1, Pi.single_eq_same],
    fun n m h => by rw [h1, Pi.single_eq_of_ne h.symm], hp.symm⟩

/-- A splitting of a bounded object gives a decomposition into the cohomology objects `H^n(X)`, with
the inclusions `s.ι n`. -/
noncomputable def decomposition (hX : t.bounded X) : t.DegreeDecomposition X where
  obj n := (t.coh n).obj X
  ι := s.ι
  support := (s.exists_π hX).choose
  π := (s.exists_π hX).choose_spec.choose
  isLE _ := inferInstance
  isGE _ := inferInstance
  ι_π := (s.exists_π hX).choose_spec.choose_spec.1
  ι_π_of_ne h := (s.exists_π hX).choose_spec.choose_spec.2.1 _ _ h
  sum_π_ι := (s.exists_π hX).choose_spec.choose_spec.2.2

@[simp] theorem decomposition_ι (hX : t.bounded X) : (s.decomposition hX).ι = s.ι := rfl

/-- The projection of a bounded object `X` to the summand `H^n(X)` of a splitting. -/
noncomputable def proj (hX : t.bounded X) (n : ℤ) : X ⟶ (t.coh n).obj X := (s.decomposition hX).π n

theorem ι_proj (hX : t.bounded X) (n : ℤ) : s.ι n ≫ s.proj hX n = 𝟙 _ :=
  (s.decomposition hX).ι_π n

theorem ι_proj_of_ne (hX : t.bounded X) {n m : ℤ} (h : n ≠ m) : s.ι n ≫ s.proj hX m = 0 :=
  (s.decomposition hX).ι_π_of_ne h

theorem sum_proj_ι (hX : t.bounded X) :
    ∑ n ∈ (s.decomposition hX).support, s.proj hX n ≫ s.ι n = 𝟙 X := (s.decomposition hX).sum_π_ι

/-- The projections of a splitting restrict to the projections `τ_{≤ n} X ⟶ H^n(X)`. -/
theorem truncLEι_proj (hX : t.bounded X) (n : ℤ) :
    (t.truncLEι n).app X ≫ s.proj hX n = (t.cohπ n).app X := by
  have h1 : (𝟙 _ - (t.cohπ n).app X ≫ s.σ n) ≫ (t.cohπ n).app X = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, s.σ_π, Category.comp_id, Category.id_comp, sub_self]
  obtain ⟨g, hg⟩ := t.exists_eq_comp_of_comp_cohπ_eq_zero (sub_add_cancel n 1) _ h1
  have h2 : (g ≫ (t.truncLEι (n - 1)).app X) ≫ s.proj hX n = 0 :=
    comp_eq_zero_of_mem_homLE (mem_homLE.2 ⟨g, rfl⟩) _ (sub_one_lt n)
  rw [← hg, Category.assoc, Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h2
  rw [h2, Category.assoc, ← Category.assoc (s.σ n)]
  exact (congrArg _ (s.ι_proj hX n)).trans (Category.comp_id _)

/-- A splitting is determined by its inclusions. -/
theorem ext_ι {s s' : t.Splitting X} (h : ∀ n, s.ι n = s'.ι n) : s = s' :=
  Splitting.ext (funext fun n => t.to_truncLE_obj_ext (h n))

/-- Changing the inclusions by morphisms that lower the degree gives another splitting. -/
noncomputable def ofSubMem (j : ∀ n, (t.coh n).obj X ⟶ X)
    (hj : ∀ n, j n - s.ι n ∈ t.homLE (n - 1) _ X) : t.Splitting X where
  σ n := t.liftTruncLE (j n) n
  σ_π n := by
    obtain ⟨g, hg⟩ := mem_homLE.1 (hj n)
    have h : t.liftTruncLE (j n) n - s.σ n =
        g ≫ (t.natTransTruncLEOfLE (n - 1) n (by lia)).app X := by
      refine t.to_truncLE_obj_ext ?_
      rw [Category.assoc, natTransTruncLEOfLE_ι_app, hg, Preadditive.sub_comp, liftTruncLE_ι, ι]
    rw [← s.σ_π n, ← sub_eq_zero, ← Preadditive.sub_comp, h, Category.assoc,
      natTransTruncLEOfLE_cohπ (by lia), comp_zero]

@[simp] theorem ofSubMem_ι (j : ∀ n, (t.coh n).obj X ⟶ X)
    (hj : ∀ n, j n - s.ι n ∈ t.homLE (n - 1) _ X) (n : ℤ) : (s.ofSubMem j hj).ι n = j n :=
  t.liftTruncLE_ι _ _

end Splitting

namespace DegreeDecomposition

variable (D : t.DegreeDecomposition X)

theorem isLE_of_support {b : ℤ} (h : ∀ n ∈ D.support, n ≤ b) : t.IsLE X b := by
  refine (t.isLE_iff_orthogonal b (b + 1) rfl X).2 fun Y f _ => ?_
  rw [← Category.id_comp f, ← D.sum_π_ι, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun n hn => by
    have := h n hn
    rw [Category.assoc, t.zero (D.ι n ≫ f) n (b + 1), comp_zero]

theorem isGE_of_support {a : ℤ} (h : ∀ n ∈ D.support, a ≤ n) : t.IsGE X a := by
  refine (t.isGE_iff_orthogonal (a - 1) a (by lia) X).2 fun Y f _ => ?_
  rw [D.eq_sum f]
  exact Finset.sum_eq_zero fun n hn => by
    have := h n hn
    rw [t.zero (f ≫ D.π n) (a - 1) n, zero_comp]

theorem bounded (D : t.DegreeDecomposition X) : t.bounded X := by
  obtain ⟨a, ha⟩ := D.support.bddBelow
  obtain ⟨b, hb⟩ := D.support.bddAbove
  exact ⟨⟨a, D.isGE_of_support fun n hn => ha hn⟩, b, D.isLE_of_support fun n hn => hb hn⟩

/-- A decomposition is an isomorphism of `X` with a finite direct sum. -/
noncomputable def isoBiproduct : (⨁ fun n : D.support => D.obj n) ≅ X where
  hom := biproduct.desc fun n => D.ι n
  inv := biproduct.lift fun n => D.π n
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun n => biproduct.hom_ext _ _ fun m => ?_
    by_cases h : n = m
    · subst h; simp [D.ι_π]
    · simp [D.ι_π_of_ne fun h' => h (Subtype.ext h'), biproduct.ι_π_ne _ h]
  inv_hom_id := by
    rw [biproduct.lift_desc, Finset.sum_coe_sort D.support fun n => D.π n ≫ D.ι n, D.sum_π_ι]

variable [IsTriangulated C]

/-- A decomposition of `X` into objects in one degree gives a splitting of `X`. -/
noncomputable def toSplitting : t.Splitting X :=
  Splitting.ofMaps D.obj D.ι D.isLE D.isGE fun n => D.isIso_coh_map_ι n

/-- The splitting has the same idempotents as the decomposition. -/
theorem toSplitting_π_comp_ι (hX : t.bounded X) (n : ℤ) :
    (D.toSplitting.decomposition hX).π n ≫ D.toSplitting.ι n = D.π n ≫ D.ι n := by
  choose κ hκ using Splitting.exists_ι_ofMaps D.isLE D.isGE fun n => D.isIso_coh_map_ι n
  exact π_comp_ι_eq (D := D.toSplitting.decomposition hX) κ hκ

omit [IsTriangulated C]

/-- The decomposition of `X'` given by a decomposition of `X` and an isomorphism `X ≅ X'`. -/
@[simps]
def ofIso {X' : C} (e : X ≅ X') : t.DegreeDecomposition X' where
  obj := D.obj
  ι n := D.ι n ≫ e.hom
  π n := e.inv ≫ D.π n
  support := D.support
  isLE := D.isLE
  isGE := D.isGE
  ι_π n := by simp [D.ι_π]
  ι_π_of_ne h := by simp [D.ι_π_of_ne h]
  sum_π_ι := by
    have h (n : ℤ) : (e.inv ≫ D.π n) ≫ D.ι n ≫ e.hom = e.inv ≫ (D.π n ≫ D.ι n) ≫ e.hom := by
      simp only [Category.assoc]
    simp only [h]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, D.sum_π_ι, Category.id_comp, e.inv_hom_id]

section Map

variable {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasZeroObject C'] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C'] {t' : TStructure C'} (G : C ⥤ C')
  [G.Additive] (r : ℤ)

/-- The image of a decomposition of `X` under an additive functor `G` that maps the summand `obj n`,
in degree `n`, to an object in degree `n + r`, for all `n`. Nothing is asked of `G` on other
objects. -/
@[simps]
def mapOfObj (hLE : ∀ n, t'.IsLE (G.obj (D.obj n)) (n + r))
    (hGE : ∀ n, t'.IsGE (G.obj (D.obj n)) (n + r)) : t'.DegreeDecomposition (G.obj X) where
  obj n := G.obj (D.obj (n - r))
  ι n := G.map (D.ι (n - r))
  π n := G.map (D.π (n - r))
  support := D.support.map (addRightEmbedding r)
  isLE n := by simpa using hLE (n - r)
  isGE n := by simpa using hGE (n - r)
  ι_π n := by rw [← G.map_comp, D.ι_π, G.map_id]
  ι_π_of_ne h := by rw [← G.map_comp, D.ι_π_of_ne (by lia), G.map_zero]
  sum_π_ι := by
    have h (n : ℤ) : D.π (n + r - r) ≫ D.ι (n + r - r) = D.π n ≫ D.ι n := by
      rw [add_sub_cancel_right]
    simp only [Finset.sum_map, ← G.map_comp]
    rw [← G.map_sum, ← G.map_id, ← D.sum_π_ι]
    exact congrArg G.map (Finset.sum_congr rfl fun n _ => h n)

/-- The image of a decomposition of `X` under an additive functor `G` that maps objects in degree
`n` to objects in degree `n + r`. For `r = 0` this holds for the functors that are exact for the
t-structures. -/
@[simps! obj ι π support]
def map (hLE : ∀ Y n, t.IsLE Y n → t'.IsLE (G.obj Y) (n + r))
    (hGE : ∀ Y n, t.IsGE Y n → t'.IsGE (G.obj Y) (n + r)) : t'.DegreeDecomposition (G.obj X) :=
  D.mapOfObj G r (fun n => hLE _ n (D.isLE n)) fun n => hGE _ n (D.isGE n)

end Map

end DegreeDecomposition

/-- The splitting that is given by the decomposition of a splitting `s` is `s`. -/
@[simp] theorem Splitting.toSplitting_decomposition [IsTriangulated C] (s : t.Splitting X)
    (hX : t.bounded X) : (s.decomposition hX).toSplitting = s := by
  refine Splitting.ext_ι fun n => ?_
  set s' := (s.decomposition hX).toSplitting with hs'
  obtain ⟨κ, hκ⟩ : ∃ κ : (t.coh n).obj X ≅ (t.coh n).obj X, s'.ι n = κ.hom ≫ s.ι n :=
    Splitting.exists_ι_ofMaps (s.decomposition hX).isLE (s.decomposition hX).isGE
      (fun n => (s.decomposition hX).isIso_coh_map_ι n) n
  -- the composition with the projection to `H^n(X)` shows that `κ` is the identity
  have h1 : s'.σ n = κ.hom ≫ s.σ n := t.to_truncLE_obj_ext <| by
    rw [Category.assoc]; exact hκ
  have h2 : κ.hom = 𝟙 _ := by
    have h3 := s'.σ_π n
    rwa [h1, Category.assoc, s.σ_π, Category.comp_id] at h3
  rw [hκ, h2, Category.id_comp]

/-- An object has a splitting and is bounded if and only if it is a finite direct sum of objects in
one degree. -/
theorem nonempty_splitting_iff [IsTriangulated C] :
    t.bounded X ∧ Nonempty (t.Splitting X) ↔ Nonempty (t.DegreeDecomposition X) :=
  ⟨fun ⟨hX, ⟨s⟩⟩ => ⟨s.decomposition hX⟩, fun ⟨D⟩ => ⟨D.bounded, ⟨D.toSplitting⟩⟩⟩

end CategoryTheory.Triangulated.TStructure
