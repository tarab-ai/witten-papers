/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.MappingCone
import Geomlib.Sheaves.LocalComplex
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Homology.Functor
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Families of modules with a local differential

Let `S` be a set of finite sets, ordered by inclusion. A complex of diagrams of modules on `S` has a
total differential on the product of all its modules, the sum of the inner differentials with signs
and of the coboundary. This differential is local: its component at `J` depends only on the
components at the sets `I ⊆ J`. A minimal model of the complex has also a local differential, but it
is in general not the total differential of a complex of diagrams. This file is about all families
of graded modules with a local differential, and about the local maps between them.

## Main definitions

* `FaceDiagram.LocalFamily S R`: a family of graded modules with a local differential of degree `1`.
* `FaceDiagram.LocalFamily.ofDiagram`, `FaceDiagram.LocalFamily.ofComplex`: the families of a
  diagram and of a complex of diagrams.
* `FaceDiagram.LocalFamily.localHom X Y n`: the local maps of degree `n`, with the differential
  `FaceDiagram.LocalFamily.bracket`, which maps `f` to `D f - (-1) ^ n f D`.
* `FaceDiagram.LocalFamily.closedHom X Y n`, `FaceDiagram.LocalFamily.boundaryHom X Y n`: the closed
  local maps and the boundaries.
* `FaceDiagram.LocalFamily.EndCohomology X`: the cohomology algebra of the local endomorphisms.
* `FaceDiagram.LocalFamily.HomotopyEquivalent X Y`: the existence of local maps in both directions
  that are inverse to each other up to local homotopies.

## Main results

* `FaceDiagram.LocalFamily.localHom_ofDiagram`: for diagrams the local maps of degree `n` are those
  of `FaceDiagram.localMaps`.
* `FaceDiagram.LocalFamily.bracket_comp`: the rule of Leibniz.
* `FaceDiagram.LocalFamily.comp_mem_closedHom`, `FaceDiagram.LocalFamily.comp_mem_boundaryHom`,
  `FaceDiagram.LocalFamily.comp_mem_boundaryHom'`: the compositions of closed maps are closed, and
  they are boundaries if one of the two maps is a boundary.
-/

open CategoryTheory LinearMap Finset DirectSum

universe u

namespace FaceDiagram

variable {ι : Type u} {S : Set (Finset ι)} {R : Type u} [CommRing R]

/-! ### Families with a local differential -/

variable (S R) in
/-- A family of graded modules `X I`, for `I ∈ S`, and a local differential of degree `1` on their
product, for the grading `degree + dim I`. The components `X I → X J` of the differential for
`I < J` are arbitrary; for a complex of diagrams only those with `dim J = dim I + 1` are not zero,
and they are the restrictions with signs, see `FaceDiagram.LocalFamily.ofComplex`.

The submodules of the gradings need not span the modules. Then a linear map of degree `n` is not
determined by its values at the elements that have a degree. -/
structure LocalFamily where
  /-- The modules. -/
  obj : S → Type u
  [addCommGroup : ∀ I, AddCommGroup (obj I)]
  [module : ∀ I, Module R (obj I)]
  /-- The gradings of the modules. -/
  grading : ∀ I, ℤ → Submodule R (obj I)
  /-- The differential. -/
  D : Module.End R (∀ I, obj I)
  isLocal_D : IsLocal D
  hasDegree_D : HasDegree (piGrading (fun I : S => dim I.1) grading)
    (piGrading (fun I : S => dim I.1) grading) 1 D
  D_mul_self : D * D = 0

namespace LocalFamily

attribute [instance] addCommGroup module

/-- The product of the modules. -/
abbrev Total (X : LocalFamily S R) : Type u := ∀ I, X.obj I

/-- The grading of the product. -/
abbrev totalGrading (X : LocalFamily S R) : ℤ → Submodule R X.Total :=
  piGrading (fun I : S => dim I.1) X.grading

theorem D_D (X : LocalFamily S R) (x : X.Total) : X.D (X.D x) = 0 :=
  LinearMap.congr_fun X.D_mul_self x

section Diagrams

variable [LinearOrder ι]

/-- A diagram of modules, in degree zero, with the coboundary. -/
noncomputable def ofDiagram [S.OrdConnected] (N : S ⥤ ModuleCat.{u} R) : LocalFamily S R where
  obj I := N.obj I
  grading I := concentrated R (N.obj I)
  D := cobd N
  isLocal_D := isStrictlyLocal_cobd.isLocal
  hasDegree_D := hasDegree_cobd
  D_mul_self := cobd_mul_self N

/-- **A complex of diagrams**, with its total differential `(-1) ^ dim I • d + δ`, as in
`FaceDiagram.totalFunctor`. -/
noncomputable def ofComplex [S.OrdConnected] (M : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ) :
    LocalFamily S R where
  obj I := (M.asFunctor ⋙ prodFunctor).obj I
  grading I := prodGrading (M.asFunctor.obj I)
  D := totalCobd (M.asFunctor ⋙ prodFunctor) (Functor.whiskerLeft M.asFunctor prodD)
  isLocal_D := isLocal_totalCobd _
  hasDegree_D := hasDegree_totalCobd_prodD M.asFunctor
  D_mul_self := totalCobd_prodD_mul_self M.asFunctor

end Diagrams

/-! ### Local maps -/

variable (X Y Z : LocalFamily S R) (n : ℤ)

/-- The local maps of degree `n`. -/
def localHom : Submodule R (X.Total →ₗ[R] Y.Total) where
  carrier := {f | IsLocal f ∧ HasDegree X.totalGrading Y.totalGrading n f}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨IsLocal.zero, HasDegree.zero n⟩
  smul_mem' c f hf := ⟨fun x J hx => by
    rw [LinearMap.smul_apply, Pi.smul_apply, hf.1 x J hx, smul_zero],
    fun q x hx => Submodule.smul_mem _ c (hf.2 q x hx)⟩

/-- The differential of a map of degree `n`: `f ↦ D f - (-1) ^ n f D`. -/
def bracket : (X.Total →ₗ[R] Y.Total) →ₗ[R] X.Total →ₗ[R] Y.Total where
  toFun f := Y.D ∘ₗ f - (n.negOnePow : ℤ) • f ∘ₗ X.D
  map_add' f g := by rw [LinearMap.comp_add, LinearMap.add_comp, smul_add]; abel
  map_smul' c f := by
    rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_comm, RingHom.id_apply, smul_sub]

/-- The closed local maps of degree `n`: the local maps with `D f = (-1) ^ n f D`. -/
def closedHom : Submodule R (X.Total →ₗ[R] Y.Total) := localHom X Y n ⊓ ker (bracket X Y n)

/-- The boundaries of degree `n`: the maps `D h - (-1) ^ (n - 1) h D` with `h` local of degree
`n - 1`. -/
def boundaryHom : Submodule R (X.Total →ₗ[R] Y.Total) :=
  (localHom X Y (n - 1)).map (bracket X Y (n - 1))

variable {X Y Z n}

theorem mem_localHom_iff {f : X.Total →ₗ[R] Y.Total} :
    f ∈ localHom X Y n ↔ IsLocal f ∧ HasDegree X.totalGrading Y.totalGrading n f :=
  Iff.rfl

/-- For diagrams of modules in degree zero the local maps of degree `n` are those of
`FaceDiagram.localMaps`. -/
theorem localHom_ofDiagram [LinearOrder ι] [S.OrdConnected] [Finite S] (M N : S ⥤ ModuleCat.{u} R) :
    localHom (ofDiagram M) (ofDiagram N) n = localMaps M N n :=
  Submodule.ext fun _ => mem_localMaps_iff.symm

theorem bracket_apply (f : X.Total →ₗ[R] Y.Total) (x : X.Total) :
    bracket X Y n f x = Y.D (f x) - (n.negOnePow : ℤ) • f (X.D x) :=
  rfl

theorem mem_closedHom_iff {f : X.Total →ₗ[R] Y.Total} :
    f ∈ closedHom X Y n ↔ f ∈ localHom X Y n ∧ Y.D ∘ₗ f = (n.negOnePow : ℤ) • f ∘ₗ X.D :=
  and_congr_right fun _ => sub_eq_zero

theorem mem_boundaryHom_iff {f : X.Total →ₗ[R] Y.Total} {m : ℤ} (h : m + 1 = n) :
    f ∈ boundaryHom X Y n ↔ ∃ g ∈ localHom X Y m, bracket X Y m g = f := by
  obtain rfl : m = n - 1 := by omega
  exact Submodule.mem_map

theorem comp_mem_localHom {a b c : ℤ} (h : a + b = c) {g : Y.Total →ₗ[R] Z.Total}
    {f : X.Total →ₗ[R] Y.Total} (hg : g ∈ localHom Y Z b) (hf : f ∈ localHom X Y a) :
    g ∘ₗ f ∈ localHom X Z c :=
  ⟨hg.1.comp hf.1, hg.2.comp' hf.2 h⟩

theorem bracket_mem_localHom {m : ℤ} (h : n + 1 = m) {f : X.Total →ₗ[R] Y.Total}
    (hf : f ∈ localHom X Y n) : bracket X Y n f ∈ localHom X Y m :=
  Submodule.sub_mem _ (comp_mem_localHom h ⟨Y.isLocal_D, Y.hasDegree_D⟩ hf)
    (zsmul_mem (comp_mem_localHom (by omega) hf ⟨X.isLocal_D, X.hasDegree_D⟩) _)

/-- The rule of Leibniz: `[D, g f] = [D, g] f + (-1) ^ b g [D, f]` for `g` of degree `b`. -/
theorem bracket_comp {a b c : ℤ} (h : a + b = c) (g : Y.Total →ₗ[R] Z.Total)
    (f : X.Total →ₗ[R] Y.Total) : bracket X Z c (g ∘ₗ f) =
      bracket Y Z b g ∘ₗ f + (b.negOnePow : ℤ) • g ∘ₗ bracket X Y a f := by
  subst h
  refine LinearMap.ext fun x => ?_
  simp only [bracket_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_sub, map_zsmul, smul_sub, smul_smul, Int.negOnePow_add, Units.val_mul]
  rw [mul_comm (a.negOnePow : ℤ)]
  abel

theorem bracket_bracket {m : ℤ} (h : n + 1 = m) (f : X.Total →ₗ[R] Y.Total) :
    bracket X Y m (bracket X Y n f) = 0 := by
  subst h
  refine LinearMap.ext fun x => ?_
  simp only [bracket_apply, map_sub, map_zsmul, D_D, Int.negOnePow_succ, Units.val_neg, map_zero,
    smul_zero, sub_zero, zero_sub, neg_smul, sub_neg_eq_add, neg_add_cancel, LinearMap.zero_apply]

theorem boundaryHom_le_closedHom : boundaryHom X Y n ≤ closedHom X Y n := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := (mem_boundaryHom_iff (sub_add_cancel n 1)).1 hf
  exact ⟨bracket_mem_localHom (sub_add_cancel n 1) hg, bracket_bracket (sub_add_cancel n 1) g⟩

theorem comp_mem_closedHom {a b c : ℤ} (h : a + b = c) {g : Y.Total →ₗ[R] Z.Total}
    {f : X.Total →ₗ[R] Y.Total} (hg : g ∈ closedHom Y Z b) (hf : f ∈ closedHom X Y a) :
    g ∘ₗ f ∈ closedHom X Z c := by
  refine ⟨comp_mem_localHom h hg.1 hf.1, ?_⟩
  change bracket X Z c (g ∘ₗ f) = 0
  rw [bracket_comp h, show bracket Y Z b g = 0 from hg.2,
    show bracket X Y a f = 0 from hf.2, LinearMap.zero_comp, LinearMap.comp_zero, smul_zero,
    add_zero]

/-- The composition of a boundary and a closed map is a boundary. -/
theorem comp_mem_boundaryHom {a b c : ℤ} (h : a + b = c) {g : Y.Total →ₗ[R] Z.Total}
    {f : X.Total →ₗ[R] Y.Total} (hg : g ∈ boundaryHom Y Z b) (hf : f ∈ closedHom X Y a) :
    g ∘ₗ f ∈ boundaryHom X Z c := by
  obtain ⟨k, hk, rfl⟩ := (mem_boundaryHom_iff (sub_add_cancel b 1)).1 hg
  have h1 : a + (b - 1) = c - 1 := by omega
  refine (mem_boundaryHom_iff (sub_add_cancel c 1)).2 ⟨k ∘ₗ f, comp_mem_localHom h1 hk hf.1, ?_⟩
  rw [bracket_comp h1, show bracket X Y a f = 0 from hf.2, LinearMap.comp_zero, smul_zero, add_zero]

/-- The composition of a closed map and a boundary is a boundary. -/
theorem comp_mem_boundaryHom' {a b c : ℤ} (h : a + b = c) {g : Y.Total →ₗ[R] Z.Total}
    {f : X.Total →ₗ[R] Y.Total} (hg : g ∈ closedHom Y Z b) (hf : f ∈ boundaryHom X Y a) :
    g ∘ₗ f ∈ boundaryHom X Z c := by
  obtain ⟨k, hk, rfl⟩ := (mem_boundaryHom_iff (sub_add_cancel a 1)).1 hf
  have h1 : a - 1 + b = c - 1 := by omega
  refine (mem_boundaryHom_iff (sub_add_cancel c 1)).2 ⟨(b.negOnePow : ℤ) • g ∘ₗ k,
    zsmul_mem (comp_mem_localHom h1 hg.1 hk) _, ?_⟩
  rw [map_zsmul, bracket_comp h1, show bracket Y Z b g = 0 from hg.2, LinearMap.zero_comp, zero_add,
    smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

theorem id_mem_closedHom : LinearMap.id ∈ closedHom X X 0 :=
  mem_closedHom_iff.2 ⟨⟨IsLocal.id, HasDegree.id⟩, by simp⟩

/-! ### The cohomology algebra -/

variable (X) in
/-- The closed local endomorphisms of degree `n`. -/
abbrev closedEnd (n : ℤ) : Submodule R (Module.End R X.Total) := closedHom X X n

/-- The closed local endomorphisms of all degrees form a graded algebra, with the composition. No
sign occurs. -/
instance : SetLike.GradedMonoid (closedEnd X) where
  one_mem := id_mem_closedHom
  mul_mem a b _ _ hg hf := comp_mem_closedHom (add_comm b a) hg hf

variable (X) in
/-- The boundaries as an ideal of the graded algebra of the closed local endomorphisms. -/
def boundaryIdeal : Ideal (⨁ n, closedEnd X n) where
  carrier := {x | ∀ n, (x n : X.Total →ₗ[R] X.Total) ∈ boundaryHom X X n}
  add_mem' hx hy n := Submodule.add_mem _ (hx n) (hy n)
  zero_mem' n := Submodule.zero_mem _
  smul_mem' c x hx n := by
    classical
    rw [smul_eq_mul, coe_mul_apply]
    exact Submodule.sum_mem _ fun ab h => comp_mem_boundaryHom'
      ((add_comm _ _).trans (mem_filter.1 h).2) (c ab.1).2 (hx ab.2)

theorem mem_boundaryIdeal_iff {x : ⨁ n, closedEnd X n} :
    x ∈ boundaryIdeal X ↔ ∀ n, (x n : X.Total →ₗ[R] X.Total) ∈ boundaryHom X X n :=
  Iff.rfl

theorem of_mem_boundaryIdeal_iff {f : closedEnd X n} :
    DirectSum.of (closedEnd X ·) n f ∈ boundaryIdeal X ↔ f.1 ∈ boundaryHom X X n := by
  refine ⟨fun h => ?_, fun h m => ?_⟩
  · have h1 := h n
    rwa [DirectSum.of_eq_same] at h1
  · by_cases hm : n = m
    · subst hm
      rwa [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)]
      exact Submodule.zero_mem _

instance : (boundaryIdeal X).IsTwoSided where
  mul_mem_of_left {x} c hx n := by
    classical
    rw [coe_mul_apply]
    exact Submodule.sum_mem _ fun ab h => comp_mem_boundaryHom
      ((add_comm _ _).trans (mem_filter.1 h).2) (hx ab.1) (c ab.2).2

variable (X) in
/-- **The cohomology algebra of the local endomorphisms.** -/
abbrev EndCohomology : Type u := (⨁ n, closedEnd X n) ⧸ boundaryIdeal X

/-! ### Homotopy equivalence -/

variable (X Y) in
/-- Two families are homotopy equivalent if there are closed local maps of degree `0` between them
that are inverse to each other up to local homotopies of degree `-1`. -/
def HomotopyEquivalent : Prop :=
  ∃ f ∈ localHom X Y 0, ∃ g ∈ localHom Y X 0, ∃ k ∈ localHom X X (-1), ∃ k' ∈ localHom Y Y (-1),
    IsHomotopyEquiv X.D Y.D f g k k'

theorem HomotopyEquivalent.refl (X : LocalFamily S R) : HomotopyEquivalent X X :=
  ⟨_, id_mem_closedHom.1, _, id_mem_closedHom.1, 0, Submodule.zero_mem _, 0, Submodule.zero_mem _,
    rfl, rfl, by simp [Module.End.one_eq_id], by simp [Module.End.one_eq_id]⟩

theorem HomotopyEquivalent.symm (h : HomotopyEquivalent X Y) : HomotopyEquivalent Y X :=
  let ⟨f, hf, g, hg, k, hk, k', hk', h⟩ := h
  ⟨g, hg, f, hf, k', hk', k, hk, h.symm⟩

/-- A map of degree `0` that commutes with the differentials is closed. -/
theorem mem_closedHom_zero {f : X.Total →ₗ[R] Y.Total} (hf : f ∈ localHom X Y 0)
    (h : f ∘ₗ X.D = Y.D ∘ₗ f) : f ∈ closedHom X Y 0 :=
  mem_closedHom_iff.2 ⟨hf, by simp [h]⟩

/-- In a homotopy equivalence the difference of `1` and `g f` is a boundary. -/
theorem _root_.LinearMap.IsHomotopyEquiv.one_sub_mem_boundaryHom {f : X.Total →ₗ[R] Y.Total}
    {g : Y.Total →ₗ[R] X.Total} {k : Module.End R X.Total} {k' : Module.End R Y.Total}
    (h : IsHomotopyEquiv X.D Y.D f g k k') (hk : k ∈ localHom X X (-1)) :
    LinearMap.id - g ∘ₗ f ∈ boundaryHom X X 0 := by
  refine (mem_boundaryHom_iff (neg_add_cancel 1)).2 ⟨k, hk, ?_⟩
  refine Eq.trans ?_ h.homotopy.symm
  change X.D ∘ₗ k - (((-1 : ℤ).negOnePow : ℤˣ) : ℤ) • k ∘ₗ X.D = _
  rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul,
    sub_neg_eq_add]
  rfl

end LocalFamily

end FaceDiagram
