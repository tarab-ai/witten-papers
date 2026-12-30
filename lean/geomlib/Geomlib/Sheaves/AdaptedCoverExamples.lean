/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCoverCircleExamples
import Geomlib.Sheaves.ConicCoverWallExamples
import Geomlib.Sheaves.LocallyConstantConic
import Geomlib.Sheaves.PerverseTwoSupportsExamples

/-!
# Examples of adapted coverings, and why every stratum needs a vertex

The theorem `ConicCover.eq_zero_of_stalk_vertex` says that an endomorphism of a perverse cohomology
object is zero if it is zero on the stalks at the vertices of an adapted covering. We give an
example on the interval `[0, 1]` that satisfies all hypotheses. We also give a covering of the
disjoint union of a point and `[0, 1]`, and an endomorphism of a perverse sheaf that is zero at all
vertices except one and is not zero. So the condition at this vertex cannot be left out.

## Main results

* `AdaptedCoverExamples.isAdapted_twisted`: a sheaf on the circle that is not constant.
* `AdaptedCoverExamples.isConicComplex_const`: a constant sheaf with stalks of infinite dimension.
* `AdaptedCoverExamples.eq_zero_of_stalk_vertex`: the example on the interval.
* `AdaptedCoverExamples.cover`: the covering of the disjoint union.
* `AdaptedCoverExamples.isAdapted_atBoth`: the covering is adapted to a perverse sheaf with two
  supports.
* `AdaptedCoverExamples.exists_ne_zero`: the endomorphism that is not zero.
-/

open CategoryTheory Limits Pretriangulated Triangulated TopologicalSpace DerivedCategory

universe w w' v u

namespace AdaptedCoverExamples

open ModuleSheaf PerverseTStructure LefschetzExamples PerverseClopenExamples
  PerverseTwoSupportsExamples ModuleSheaf.Interval

/-! ### A locally constant sheaf on the circle -/

/-- **Example** for `ConicCover.IsAdapted` and `ConicCover.isConic_of_isLocallyConstant`: every
conic covering of the circle is adapted to the locally constant sheaf of rank `1` with the twist
`t`. For `t ≠ 1` this sheaf is not constant. -/
theorem isAdapted_twisted [∀ Y : TopCat.{0}, HasDerivedCategory.{w} (ModuleSheaf ℚ Y)]
    {N : Type v} [PartialOrder N] (𝔘 : ConicCover N ConicCover.Circle.T) {t : ℚ} (ht : t ≠ 0) :
    𝔘.IsAdapted fun n : ℤ => (singleFunctor (ModuleSheaf ℚ ConicCover.Circle.T) n).obj
      (ConicCover.Circle.twisted t) :=
  .of_isLocalSystem 𝔘 (fun n => ⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩) fun n j => by
    obtain rfl | hj := eq_or_ne j n
    · refine IsLocalSystem.of_iso (fun x => ?_)
        ((singleFunctorCompHomologyFunctorIso _ j).app (ConicCover.Circle.twisted t)).symm
      obtain ⟨U, hx, e⟩ := ConicCover.Circle.exists_pullback_twisted_iso ht x
      exact ⟨U, hx, .of ℚ ℚ, inferInstance, e⟩
    · exact isLocalSystem_of_isZero (isZero_homologyFunctor_singleFunctor_obj hj _)

/-! ### A constant sheaf with stalks of infinite dimension -/

/-- **Example** for `ConicCover.isConicComplex_of_isLocallyConstant`: the constant sheaf with the
stalk `V`, in one degree, is conic for every conic covering of `X`, and the dimension of `V` may be
infinite. In this case it is not a local system, so `ConicCover.IsAdapted.of_isLocalSystem` cannot
be used for it. -/
theorem isConicComplex_const {k : Type u} [Field k] {X : TopCat.{u}} [Nonempty X]
    [HasDerivedCategory.{w} (ModuleSheaf k X)] {N : Type v} [PartialOrder N] (𝔘 : ConicCover N X)
    {V : ModuleCat.{u} k} (hV : ¬ Module.Finite k V) (n : ℤ) :
    𝔘.isConicComplex k ((singleFunctor (ModuleSheaf k X) n).obj ((const k X).obj V)) ∧
      ¬ IsLocalSystem ((const k X).obj V) := by
  constructor
  · refine 𝔘.isConicComplex_of_isLocallyConstant
      ⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩ fun j => ?_
    obtain rfl | hj := eq_or_ne j n
    · exact (isLocallyConstant_const V).of_iso
        ((singleFunctorCompHomologyFunctorIso (ModuleSheaf k X) j).app _).symm
    · have h : IsZero ((homologyFunctor (ModuleSheaf k X) j).obj ((singleFunctor _ n).obj
        ((const k X).obj V))) := isZero_homologyFunctor_singleFunctor_obj hj _
      exact (isLocalSystem_iff.1 (isLocalSystem_of_isZero h)).1
  · obtain ⟨x⟩ := ‹Nonempty X›
    intro h
    have : Module.Finite k ((const k X ⋙ stalk k x).obj V) := h.finite_stalk x
    exact hV (Module.Finite.equiv ((constStalkIso k x).app V).toLinearEquiv)

/-! ### The perverse cohomology of a constant complex -/

section Const

variable {k : Type u} [Field k] [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

/-- The vector space `H^{n - N}(V)`, placed in the degree `-N`. -/
noncomputable abbrev cohShift (V : DerivedCategory (ModuleCat.{u} k)) (N : ℕ) (n : ℤ) :
    DerivedCategory (ModuleCat.{u} k) :=
  ((singleFunctor (ModuleCat.{u} k) (n - N)).obj
    ((homologyFunctor (ModuleCat.{u} k) (n - N)).obj V))⟦n⟧

theorem bounded_cohShift (V : DerivedCategory (ModuleCat.{u} k)) (N : ℕ) (n : ℤ) :
    TStructure.t.bounded (cohShift V N n) :=
  ⟨⟨_, TStructure.t.isGE_shift _ (n - N) n (-N) (by ring)⟩,
    ⟨_, TStructure.t.isLE_shift _ (n - N) n (-N) (by ring)⟩⟩

theorem finite_homology_cohShift {V : DerivedCategory (ModuleCat.{u} k)}
    (hV : ∀ n, Module.Finite k ((homologyFunctor (ModuleCat.{u} k) n).obj V)) (N : ℕ) (n j : ℤ) :
    Module.Finite k ((homologyFunctor (ModuleCat.{u} k) j).obj (cohShift V N n)) := by
  let W := (homologyFunctor (ModuleCat.{u} k) (n - N)).obj V
  let S := (singleFunctor (ModuleCat.{u} k) (n - N)).obj W
  let e : (homologyFunctor (ModuleCat.{u} k) j).obj (S⟦n⟧) ≅
      (homologyFunctor (ModuleCat.{u} k) (j + n)).obj S :=
    ((homologyFunctor (ModuleCat.{u} k) 0).shiftIso n j (j + n) (add_comm n j)).app S
  have h : Module.Finite k ((homologyFunctor (ModuleCat.{u} k) (j + n)).obj S) := by
    by_cases h : j + n = n - N
    · rw [h]
      have : Module.Finite k W := hV _
      exact Module.Finite.equiv (M := W)
        ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) (n - N)).app W).symm.toLinearEquiv
    · have := ModuleCat.isZero_iff_subsingleton.1 (isZero_homologyFunctor_singleFunctor_obj h W)
      infer_instance
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- The perverse cohomology of a constant complex. -/
theorem nonempty_coh_const_iso [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]
    {X : TopCat.{u}} [Nonempty X] (N : ℕ)
    (V : DerivedCategory (ModuleCat.{u} k)) (n : ℤ) :
    Nonempty (((perverse X N k).coh ((const k X).mapDerivedCategory.obj V) n).obj ≅
      (const k X).mapDerivedCategory.obj (cohShift V N n)) := by
  let G := (const k X).mapDerivedCategory
  let p := perverse X N k
  obtain ⟨e⟩ := TStructure.nonempty_coh_obj_iso (t := TStructure.t) (t' := p.t) G (r := N)
    (fun K n h => perverse_isLE_iff.2 fun x j hj => ((DerivedCategory.isLE_iff _ _).1 h j
      (by lia)).of_iso ((constStalkHomologyIso x j).app K))
    (fun K n h => perverse_isGE_iff.2 fun x j hj => ((DerivedCategory.isGE_iff _ _).1 h j
      (by lia)).of_iso ((constStalkHomologyIso x j).app K)) V (n - N)
  rw [sub_add_cancel] at e
  obtain ⟨e'⟩ := nonempty_coh_iso (n - N) V
  let := p.t.hasHeartFullSubcategory
  exact ⟨(p.t.shiftHeartCohCompιHeart p.Perv n).app _ ≪≫
    (shiftFunctor _ n).mapIso (e ≪≫ G.mapIso e') ≪≫ ((G.commShiftIso n).app _).symm⟩

end Const

/-! ### The interval -/

section Interval

variable (k : Type) [Field k] [∀ Y : TopCat.{0}, HasDerivedCategory.{w} (ModuleSheaf k Y)]
  [HasDerivedCategory.{w'} (ModuleCat.{0} k)]

/-- The open interval `(0, 1)` in `[0, 1]`. -/
def U : Opens I := ⟨Set.Ioo 0 1, isOpen_Ioo⟩

instance : ContractibleSpace I := contractibleSpace_unitInterval

instance : ContractibleSpace U := by
  have h1 : ContractibleSpace (Set.Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (Set.nonempty_Ioo.2 one_pos)
  let e : U ≃ₜ Set.Ioo (0 : ℝ) 1 :=
    { toFun x := ⟨x.1.1, x.2.1, x.2.2⟩
      invFun x := ⟨⟨x, x.2.1.le, x.2.2.le⟩, x.2.1, x.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace

/-- **Example** for `ConicCover.eq_zero_of_stalk_vertex`. The space is `[0, 1]` with the covering
`ConicCover.Wall.cover` and the vertices `0` and `1`, the complex on `U = (0, 1)` is
`constTorus k U`, and `U` has the dimension `N`. -/
theorem eq_zero_of_stalk_vertex (N : ℕ) (n : ℤ)
    {ψ : (const k I).mapDerivedCategory.obj (cohShift (torusComplex k) N n) ⟶
      (const k I).mapDerivedCategory.obj (cohShift (torusComplex k) N n)}
    (hψ : ∀ J, (stalk k (ConicCover.Wall.cover.cone J).vertex).mapDerivedCategory.map ψ = 0) :
    ψ = 0 := by
  have hf := finite_homology_cohShift (fun n => (finrank_homology_torusComplex (k := k) n).1) N
  have hb := bounded_cohShift (torusComplex k) N
  refine ConicCover.eq_zero_of_stalk_vertex (perverse (TopCat.of U) N k)
    (F := constTorus k (TopCat.of U)) (.of_isLocalSystem ConicCover.Wall.cover
      (fun n => bounded_mapDerivedCategory_obj _ (hb n)) fun n =>
        isLocalSystem_homology_const (hf n))
    (fun i j => bijectiveOnPullback_const _ (hb i) (hb j))
    decompositionTheorem_constTorus.isStrictlyDecomposable (fun n =>
      (nonempty_coh_const_iso N _ n).some ≪≫ ((constComplexPullbackIso _).app _).symm) hψ

/-- **Example** for `ConicCover.ι_comp_comp_π_of_stalk_vertex`, with the same data. -/
example (N : ℕ) (S : Finset ℤ)
    (α : (⨁ fun n : S => ((const k I).mapDerivedCategory.obj
        (cohShift (torusComplex k) N n))⟦(-(n : ℤ))⟧) ⟶
      ⨁ fun n : S => ((const k I).mapDerivedCategory.obj
        (cohShift (torusComplex k) N n))⟦(-(n : ℤ))⟧)
    (hα : ∀ J, (stalk k (ConicCover.Wall.cover.cone J).vertex).mapDerivedCategory.map α = 𝟙 _) :
    (∀ n m : S, (n : ℤ) < m → biproduct.ι _ n ≫ α ≫ biproduct.π _ m = 0) ∧
      ∀ n : S, biproduct.ι _ n ≫ α ≫ biproduct.π _ n = 𝟙 _ := by
  have hf := finite_homology_cohShift (fun n => (finrank_homology_torusComplex (k := k) n).1) N
  have hb := bounded_cohShift (torusComplex k) N
  exact ConicCover.ι_comp_comp_π_of_stalk_vertex (perverse (TopCat.of U) N k)
    (F := constTorus k (TopCat.of U)) (.of_isLocalSystem ConicCover.Wall.cover
      (fun n => bounded_mapDerivedCategory_obj _ (hb n)) fun n =>
        isLocalSystem_homology_const (hf n))
    (fun i j => bijectiveOnPullback_const _ (hb i) (hb j))
    decompositionTheorem_constTorus.isStrictlyDecomposable (fun n =>
      (nonempty_coh_const_iso N _ n).some ≪≫ ((constComplexPullbackIso _).app _).symm) S α hα

end Interval

/-! ### A covering of a space with an isolated point -/

/-- The disjoint union of a point and the interval `[0, 1]`. -/
abbrev Two : TopCat.{0} := TopCat.of (PUnit.{1} ⊕ unitInterval)

/-- The isolated point. -/
abbrev isolated : Two := Sum.inl PUnit.unit

/-- The interval as a cone with the vertex `0` and the base `{1}`. -/
noncomputable def segment : TopologicalCone Two :=
  .ofContinuous (.inr 0) {.inr 1} isCompact_singleton (fun p => .inr p.2) (by fun_prop)
    (fun _ => rfl) (fun b => b.2.symm)
    (fun x y _ _ h => Prod.ext (Subsingleton.elim _ _) (Sum.inr_injective h))
    fun x hx h => hx (Sum.inr_injective h)

theorem mem_carrier_segment (y : Two) : y ∈ segment.carrier ↔ ∃ t, y = .inr t := by
  refine Iff.trans (b := y = .inr 0 ∨ y ∈ Set.range fun p : ({.inr 1} : Set Two) × unitInterval =>
    (.inr p.2 : Two)) Iff.rfl ⟨?_, ?_⟩
  · rintro (rfl | ⟨p, rfl⟩)
    exacts [⟨0, rfl⟩, ⟨p.2, rfl⟩]
  · rintro ⟨t, rfl⟩
    exact .inr ⟨(⟨_, rfl⟩, t), rfl⟩

open Classical in
/-- The covering of the disjoint union of a point and `[0, 1]` by the cones `[0, 1]`, with the
vertex `0`, the point `1`, and the isolated point. -/
noncomputable def cover : ConicCover (Bool ⊕ PUnit.{1}) Two where
  index
    | .inl _ => .inr PUnit.unit
    | .inr t => if t = 1 then .inl true else .inl false
  cone
    | .inl false => segment
    | .inl true => .point (.inr 1) isClosed_singleton
    | .inr _ => .point isolated isClosed_singleton
  wall _ := ⊥
  mem_carrier_cone_iff := by
    rintro ((_ | _) | _) (_ | t)
    · exact iff_of_false (fun h => by simpa using (mem_carrier_segment _).1 h) (by simp)
    · refine iff_of_true ((mem_carrier_segment _).2 ⟨t, rfl⟩) ?_
      dsimp only
      split_ifs <;> simp
    · exact iff_of_false (fun h => Sum.inl_ne_inr h) (by simp)
    · refine Iff.trans (b := t = 1) ⟨fun h => Sum.inr_injective h, fun h => congrArg _ h⟩ ?_
      dsimp only
      split_ifs with h <;> simp [h]
    · exact iff_of_true rfl le_rfl
    · refine iff_of_false (fun h => Sum.inr_ne_inl h) ?_
      dsimp only
      split_ifs <;> simp
  mem_base_or_mem_wall_iff := by
    rintro ((_ | _) | _) (_ | t)
    · exact iff_of_false (fun h => h.elim (fun h => Sum.inl_ne_inr h) id) (by simp)
    · refine Iff.trans (b := t = 1) ⟨fun h => h.elim (fun h => Sum.inr_injective h) False.elim,
        fun h => .inl (congrArg _ h)⟩ ?_
      dsimp only
      split_ifs with h <;> simp [h]
    · exact iff_of_false (fun h => h.elim id id) (by simp)
    · refine iff_of_false (fun h => h.elim id id) ?_
      dsimp only
      split_ifs <;> simp
    · exact iff_of_false (fun h => h.elim id id) (lt_irrefl _)
    · refine iff_of_false (fun h => h.elim id id) ?_
      dsimp only
      split_ifs <;> simp
  isUnionOfRays_wall _ _ _ _ h := h.elim

/-! ### Leaving out one vertex -/

section Omit

variable {k : Type} [Field k] [∀ Y : TopCat.{0}, HasDerivedCategory.{w} (ModuleSheaf k Y)]
  {N : ℕ}

theorem isClopen_isolated : IsClopen ({isolated} : Set Two) := by
  have h : ({isolated} : Set Two) = Set.range Sum.inl :=
    Set.ext fun y => ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  rw [h]
  exact ⟨isClosed_range_inl, isOpen_range_inl⟩

theorem isPreconnected_compl_isolated : _root_.IsPreconnected ({isolated}ᶜ : Set Two) := by
  have h : ({isolated}ᶜ : Set Two) = Set.range Sum.inr := by
    ext (_ | t)
    · exact iff_of_false (fun h => h rfl) fun ⟨_, h⟩ => Sum.inr_ne_inl h
    · exact iff_of_true Sum.inr_ne_inl ⟨t, rfl⟩
  rw [h]
  exact isPreconnected_range continuous_inr

variable (k N) in
/-- The covering is adapted to the perverse sheaf `atBoth`. The strata are the isolated point and
the interval, and each of them contains a vertex. -/
theorem isAdapted_atBoth : cover.IsAdapted fun _ : Unit => atBoth k N isClopen_isolated where
  isConicComplex _ := cover.isConicComplex_of_isLocallyConstant bounded_atBoth fun n =>
    (isLocalSystem_iff.1 (isLocalSystem_homology_atBoth n)).1
  exists_stratum y := by
    by_cases hy : y = isolated
    · exact ⟨{isolated}, .inr PUnit.unit, isPreconnected_singleton, hy, rfl,
        fun _ n => (isLocalSystem_homology_atBoth n).isLocalSystemOn _⟩
    · exact ⟨{isolated}ᶜ, .inl false, isPreconnected_compl_isolated, hy, Sum.inr_ne_inl,
        fun _ n => (isLocalSystem_homology_atBoth n).isLocalSystemOn _⟩

/-- All other hypotheses of the theorem are satisfied, too: `atBoth` is strictly decomposable. -/
example : (perverse₂ k N isClopen_isolated).IsStrictlyDecomposable (atBoth k N isClopen_isolated) :=
  isStrictlyDecomposable_atBoth isPreconnected_compl_isolated

variable (k N) in
/-- **The vertex in the stratum that consists of the isolated point cannot be left out** in
`ConicCover.eq_zero_of_stalk_vertex`, here for `U = Y`. The covering is adapted to `atBoth`, see
`AdaptedCoverExamples.isAdapted_atBoth`, but an endomorphism of `atBoth` that is zero on the stalks
at the other vertices need not be zero. -/
theorem exists_ne_zero [HasDerivedCategory.{w'} (ModuleCat.{0} k)] :
    ∃ ψ : atBoth k N isClopen_isolated ⟶ atBoth k N isClopen_isolated, ψ ≠ 0 ∧
      ∀ J, (cover.cone J).vertex ≠ isolated →
        (stalk k (cover.cone J).vertex).mapDerivedCategory.map ψ = 0 :=
  ⟨projPoint k N _, projPoint_ne_zero, fun _ h => stalk_projPoint_eq_zero h⟩

end Omit

end AdaptedCoverExamples
