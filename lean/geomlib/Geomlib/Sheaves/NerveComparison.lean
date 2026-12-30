/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.BoundedDevissage
import Geomlib.Sheaves.Devissage
import Geomlib.Sheaves.DiagramDevissage
import Geomlib.Sheaves.ShiftedEndRing

/-!
# Comparison of complexes with complexes of diagrams

Let `S : C ⥤ D` and `T : C' ⥤ D` be functors that commute with the shifts. Suppose that an object
`X` of `C` and an object `Y` of `C'` are related by a morphism `ε : T Y ⟶ S X`, and `X'`, `Y'` in
the same way by `ε'`. Then a morphism `α : X ⟶ X'⟦n⟧` *corresponds* to a morphism `β : Y ⟶ Y'⟦n⟧` if
`S(α) ∘ ε = ε'⟦n⟧ ∘ T(β)`. If the two maps `Hom (X, X'⟦n⟧) ⟶ Hom (T Y, (S X')⟦n⟧) ⟵ Hom (Y, Y'⟦n⟧)`
are bijective, this is a bijection. It is linear and compatible with the composition, and no functor
from `C` to `C'` is needed.

We use this to compare complexes in an abelian category `X`, for example sheaves on a space, with
complexes of diagrams `N ⥤ V`, where `N` is a finite partially ordered set, for example the nerve of
a covering, and `V` is a simpler category, for example vector spaces. Here `D` is the derived
category of the diagrams `N ⥤ X`. The functor `T` is an exact functor `c : V ⥤ X` applied to the
values of diagrams, for example `c(W)` = the constant sheaf, and `S F` is the diagram of the
restrictions of `F` to the sets of the covering. We give criteria for the two maps to be bijective.

## Main definitions

* `CategoryTheory.ShiftedHom.Corresponds ε ε' α β`.
* `CategoryTheory.ShiftedHom.correspondenceEquiv`: the linear bijection.
* `CategoryTheory.ShiftedEnd.correspondenceEquiv`: for `X = X'`, `Y = Y'` the isomorphism of the
  algebras of shifted endomorphisms.
* `CategoryTheory.IsCoinducedFrom η I`: the objects `E` of `X` such that `S E` is coinduced from
  `I`.

## Main results

* `CategoryTheory.ShiftedHom.correspondenceEquiv_comp`,
  `CategoryTheory.ShiftedHom.correspondenceEquiv_id`: composition and identities.
* `CategoryTheory.bijectiveOnSources_onDiagrams`,
  `CategoryTheory.bijectiveOnSources_onDiagrams_of_bounded`: the comparison in the first variable
  can be tested on the values of the diagrams. By
  `CategoryTheory.forall_bijectiveOnSources_onDiagrams_iff` this criterion is sharp.
* `CategoryTheory.bijectiveOnTargets_of_isCoinducedFrom`: the comparison in the second variable for
  a complex `E` such that `S E` is coinduced. By `CategoryTheory.Functor.bijectiveOnTargets` it
  follows for the complexes that are obtained from such `E` by finitely many triangles.
-/

open CategoryTheory Limits Pretriangulated ZeroObject

universe w₁ w₂ w₃ w₄

namespace CategoryTheory

/-! ### Corresponding morphisms -/

section Roof

variable {C : Type*} [Category* C] [HasShift C ℤ] {C' : Type*} [Category* C'] [HasShift C' ℤ]
  {D : Type*} [Category* D] [HasShift D ℤ] {S : C ⥤ D} [S.CommShift ℤ] {T : C' ⥤ D} [T.CommShift ℤ]

/-- Let `S : C ⥤ D` and `T : C' ⥤ D` be functors, and let `ε : T Y ⟶ S X` and `ε' : T Y' ⟶ S X'` be
morphisms. The morphisms `α : X ⟶ X'⟦n⟧` and `β : Y ⟶ Y'⟦n⟧` *correspond* to each other if
`S(α) ∘ ε = ε'⟦n⟧ ∘ T(β)`. -/
def ShiftedHom.Corresponds {X X' : C} {Y Y' : C'} (ε : T.obj Y ⟶ S.obj X)
    (ε' : T.obj Y' ⟶ S.obj X') {n : ℤ} (α : ShiftedHom X X' n) (β : ShiftedHom Y Y' n) : Prop :=
  ε ≫ α.map S = β.map T ≫ ε'⟦n⟧'

namespace ShiftedHom.Corresponds

variable {X X' X'' : C} {Y Y' Y'' : C'} {ε : T.obj Y ⟶ S.obj X} {ε' : T.obj Y' ⟶ S.obj X'}
  {ε'' : T.obj Y'' ⟶ S.obj X''} {n m l : ℤ}

theorem mk₀_iff {f : X ⟶ X'} {g : Y ⟶ Y'} (hn : n = 0) :
    Corresponds ε ε' (mk₀ n hn f) (mk₀ n hn g) ↔ ε ≫ S.map f = T.map g ≫ ε' := by
  rw [Corresponds, map_mk₀, map_mk₀, ← mk₀_comp 0 rfl, ← comp_mk₀ _ 0 rfl, mk₀_comp_mk₀,
    mk₀_comp_mk₀]
  exact (homEquiv n hn).injective.eq_iff

/-- The identities correspond to each other. -/
theorem id : Corresponds ε ε (mk₀ 0 rfl (𝟙 X)) (mk₀ 0 rfl (𝟙 Y)) := by
  rw [mk₀_iff]
  simp

/-- The correspondence is compatible with the composition. -/
theorem comp {α : ShiftedHom X X' n} {β : ShiftedHom Y Y' n} {α' : ShiftedHom X' X'' m}
    {β' : ShiftedHom Y' Y'' m} (h : Corresponds ε ε' α β) (h' : Corresponds ε' ε'' α' β')
    (hl : m + n = l) : Corresponds ε ε'' (α.comp α' hl) (β.comp β' hl) := by
  rw [Corresponds, ← mk₀_comp 0 rfl, ← comp_mk₀ _ 0 rfl] at h h' ⊢
  rw [map_comp, map_comp, ← comp_assoc _ _ _ (add_zero n) hl (by omega), h,
    comp_assoc _ _ _ (zero_add n) (add_zero m) (by omega), h',
    comp_assoc _ _ _ hl (zero_add m) (by omega)]

section Preadditive

variable [Preadditive C] [Preadditive C'] [Preadditive D] [S.Additive] [T.Additive]
  {α α' : ShiftedHom X X' n} {β β' : ShiftedHom Y Y' n}

theorem zero : Corresponds ε ε' (0 : ShiftedHom X X' n) 0 := by simp [Corresponds]

theorem add (h : Corresponds ε ε' α β) (h' : Corresponds ε ε' α' β') :
    Corresponds ε ε' (α + α') (β + β') := by
  rw [Corresponds] at h h' ⊢
  rw [map_add, map_add, Preadditive.comp_add, Preadditive.add_comp, h, h']

omit [S.Additive] [T.Additive] in
theorem smul {R : Type*} [Ring R] [Linear R C] [Linear R C'] [Linear R D] [S.Linear R] [T.Linear R]
    (r : R) (h : Corresponds ε ε' α β) : Corresponds ε ε' (r • α) (r • β) := by
  rw [Corresponds] at h ⊢
  rw [map_smul, map_smul, Linear.comp_smul, Linear.smul_comp, h]

end Preadditive

end ShiftedHom.Corresponds

/-! ### The bijection -/

section Equiv

variable [Preadditive C] [Preadditive C'] [Preadditive D] [S.Additive] [T.Additive]
  {R : Type*} [Ring R] [Linear R C] [Linear R C'] [Linear R D] [S.Linear R] [T.Linear R]
  {X X' X'' : C} {Y Y' Y'' : C'} {ε : T.obj Y ⟶ S.obj X} {ε' : T.obj Y' ⟶ S.obj X'}
  {ε'' : T.obj Y'' ⟶ S.obj X''}

namespace ShiftedHom

variable (R X') in
/-- The linear map `α ↦ S(α) ∘ ε`. -/
private def targetsMap (ε : T.obj Y ⟶ S.obj X) (n : ℤ) :
    ShiftedHom X X' n →ₗ[R] (T.obj Y ⟶ (S.obj X')⟦n⟧) where
  toFun α := ε ≫ α.map S
  map_add' α α' := by simp
  map_smul' r α := by simp

variable (R Y) in
/-- The linear map `β ↦ ε'⟦n⟧ ∘ T(β)`. -/
private def sourcesMap (ε' : T.obj Y' ⟶ S.obj X') (n : ℤ) :
    ShiftedHom Y Y' n →ₗ[R] (T.obj Y ⟶ (S.obj X')⟦n⟧) where
  toFun β := β.map T ≫ ε'⟦n⟧'
  map_add' β β' := by simp
  map_smul' r β := by simp

variable (R) in
/-- If `α ↦ S(α) ∘ ε` and `β ↦ ε'⟦n⟧ ∘ T(β)` are bijective, then the correspondence is a linear
bijection between the morphisms `X ⟶ X'⟦n⟧` and the morphisms `Y ⟶ Y'⟦n⟧`. -/
noncomputable def correspondenceEquiv (h : S.bijectiveOnTargets ε X')
    (h' : T.bijectiveOnSources ε' Y) (n : ℤ) : ShiftedHom X X' n ≃ₗ[R] ShiftedHom Y Y' n :=
  (LinearEquiv.ofBijective (targetsMap R X' ε n) (h n)).trans
    (LinearEquiv.ofBijective (sourcesMap R Y ε' n) (h' n)).symm

variable (h : S.bijectiveOnTargets ε X') (h' : T.bijectiveOnSources ε' Y) {n : ℤ}

/-- `α` corresponds to its image. -/
theorem corresponds_correspondenceEquiv (α : ShiftedHom X X' n) :
    Corresponds ε ε' α (correspondenceEquiv R h h' n α) :=
  (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (sourcesMap R Y ε' n) (h' n)) _).symm

theorem correspondenceEquiv_eq_iff {α : ShiftedHom X X' n} {β : ShiftedHom Y Y' n} :
    correspondenceEquiv R h h' n α = β ↔ Corresponds ε ε' α β := by
  refine ⟨fun e => e ▸ corresponds_correspondenceEquiv h h' α, fun e => (h' n).1 ?_⟩
  exact (corresponds_correspondenceEquiv (R := R) h h' α).symm.trans e

/-- The bijection is compatible with the composition. -/
theorem correspondenceEquiv_comp (h₁ : S.bijectiveOnTargets ε' X'')
    (h₁' : T.bijectiveOnSources ε'' Y') (h₂ : S.bijectiveOnTargets ε X'')
    (h₂' : T.bijectiveOnSources ε'' Y) {m l : ℤ} (α : ShiftedHom X X' n) (β : ShiftedHom X' X'' m)
    (hl : m + n = l) : correspondenceEquiv R h₂ h₂' l (α.comp β hl) =
      (correspondenceEquiv R h h' n α).comp (correspondenceEquiv R h₁ h₁' m β) hl :=
  (correspondenceEquiv_eq_iff h₂ h₂').2 ((corresponds_correspondenceEquiv h h' α).comp
    (corresponds_correspondenceEquiv h₁ h₁' β) hl)

/-- The identity corresponds to the identity. -/
theorem correspondenceEquiv_id (h : S.bijectiveOnTargets ε X) (h' : T.bijectiveOnSources ε Y) :
    correspondenceEquiv R h h' 0 (mk₀ 0 rfl (𝟙 X)) = mk₀ 0 rfl (𝟙 Y) :=
  (correspondenceEquiv_eq_iff h h').2 .id

end ShiftedHom

end Equiv

section Ring

variable [Preadditive C] [Preadditive C'] [Preadditive D] [S.Additive] [T.Additive]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  {R : Type*} [CommRing R] [Linear R C] [Linear R C'] [Linear R D] [S.Linear R] [T.Linear R]
  {X : C} {Y : C'} {ε : T.obj Y ⟶ S.obj X}

namespace ShiftedEnd

variable (h : S.bijectiveOnTargets ε X) (h' : T.bijectiveOnSources ε Y)

variable (R) in
/-- The linear map of `correspondenceEquiv`. -/
private noncomputable def correspondenceLinearEquiv : ShiftedEnd X ≃ₗ[R] ShiftedEnd Y :=
  DFinsupp.mapRange.linearEquiv fun n => ShiftedHom.correspondenceEquiv R h h' n

private theorem correspondenceLinearEquiv_of {n : ℤ} (α : ShiftedHom X X n) :
    correspondenceLinearEquiv R h h' (of α) = of (ShiftedHom.correspondenceEquiv R h h' n α) :=
  DFinsupp.mapRange_single (hf := fun _ => map_zero _)

variable (R) in
/-- For one object the correspondence is an isomorphism of the algebras of shifted
endomorphisms. -/
noncomputable def correspondenceEquiv : ShiftedEnd X ≃ₐ[R] ShiftedEnd Y :=
  AlgEquiv.ofLinearEquiv (correspondenceLinearEquiv R h h')
    (fun x y => by
      induction x using ShiftedEnd.induction with
      | zero => simp only [zero_mul, map_zero]
      | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
      | of m β =>
        induction y using ShiftedEnd.induction with
        | zero => simp only [mul_zero, map_zero]
        | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
        | of n α =>
          rw [of_mul_of _ _ rfl, correspondenceLinearEquiv_of, correspondenceLinearEquiv_of,
            correspondenceLinearEquiv_of, of_mul_of _ _ rfl,
            ShiftedHom.correspondenceEquiv_comp h h' h h' h h'])

theorem correspondenceEquiv_of {n : ℤ} (α : ShiftedHom X X n) :
    correspondenceEquiv R h h' (of α) = of (ShiftedHom.correspondenceEquiv R h h' n α) :=
  correspondenceLinearEquiv_of h h' α

end ShiftedEnd

end Ring

end Roof

/-! ### Reduction to other categories -/

section Squares

variable {C : Type*} [Category* C] [HasShift C ℤ] {D : Type*} [Category* D] [HasShift D ℤ]
  {C₀ : Type*} [Category* C₀] [HasShift C₀ ℤ] {D₀ : Type*} [Category* D₀] [HasShift D₀ ℤ]

/-- If `G` is bijective on the morphisms `X ⟶ X'⟦n⟧`, then the composition with an isomorphism
`ε : Z ⟶ G X` does not change this. -/
theorem Functor.bijectiveOnTargets_of_isIso {G : C ⥤ D} [G.CommShift ℤ] {X X' : C} {Z : D}
    (ε : Z ⟶ G.obj X) [IsIso ε] (h : G.bijectiveOnTargets (𝟙 (G.obj X)) X') :
    G.bijectiveOnTargets ε X' := fun n =>
  (asIso ε).symm.homFromEquiv.bijective.comp (bijectiveOnTargets_id_iff.1 h n)

/-- If `G` is bijective on the morphisms `X' ⟶ X⟦n⟧`, then the composition with an isomorphism
`ε : G X ⟶ Z` does not change this. -/
theorem Functor.bijectiveOnSources_of_isIso {G : C ⥤ D} [G.CommShift ℤ] {X X' : C} {Z : D}
    (ε : G.obj X ⟶ Z) [IsIso ε] (h : G.bijectiveOnSources (𝟙 (G.obj X)) X') :
    G.bijectiveOnSources ε X' := fun n =>
  ((shiftFunctor D n).mapIso (asIso ε)).homToEquiv.bijective.comp
    (bijectiveOnSources_id_iff.1 h n)

/-- Let `e : C ⥤ C₀` and `e' : D ⥤ D₀` be functors with `G₀ e = e' G`, and let `ε : G Y ⟶ Z` be a
morphism. Let `e` be bijective on the morphisms `X ⟶ Y⟦n⟧` and `e'` on the morphisms `G X ⟶ Z⟦n⟧`.
Then `X` belongs to `G.bijectiveOnSources ε` if and only if `e X` belongs to
`G₀.bijectiveOnSources ε₀`, where `ε₀ : G₀ (e Y) ⟶ e' Z` is given by `e' ε`. -/
theorem Functor.bijectiveOnSources_iff_of_iso {G : C ⥤ D} [G.CommShift ℤ] {G₀ : C₀ ⥤ D₀}
    [G₀.CommShift ℤ] {e : C ⥤ C₀} [e.CommShift ℤ] {e' : D ⥤ D₀} [e'.CommShift ℤ]
    (σ : e ⋙ G₀ ≅ G ⋙ e') [NatTrans.CommShift σ.hom ℤ] {X Y : C} {Z : D} (ε : G.obj Y ⟶ Z)
    (hX : e.bijectiveOnSources (𝟙 _) X (Y := Y))
    (hX' : e'.bijectiveOnSources (𝟙 _) (G.obj X) (Y := Z)) :
    G.bijectiveOnSources ε X ↔ G₀.bijectiveOnSources (σ.hom.app Y ≫ e'.map ε) (e.obj X) := by
  refine forall_congr' fun n => ?_
  rw [bijectiveOnSources_id_iff] at hX hX'
  have key (α : ShiftedHom X Y n) :
      ShiftedHom.map (X := G.obj X) (Y := Z) (α.map G ≫ ε⟦n⟧') e' =
        σ.inv.app X ≫ (α.map e).map G₀ ≫ (σ.hom.app Y ≫ e'.map ε)⟦n⟧' := by
    have h1 := ShiftedHom.map_naturality_1 α σ
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.comp_map, ShiftedHom.comp_map] at h1
    rw [← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.map_comp _ _ (zero_add n), ShiftedHom.map_mk₀,
      ShiftedHom.comp_mk₀, ← h1]
    simp
  have h1 : Function.Bijective fun β : (e ⋙ G₀).obj X ⟶ (e'.obj Z)⟦n⟧ => σ.inv.app X ≫ β :=
    (σ.symm.app X).symm.homFromEquiv.bijective
  refine ((hX' n).of_comp_iff' _).symm.trans (.trans ?_
    ((h1.of_comp_iff' _).trans (Function.Bijective.of_comp_iff _ (hX n))))
  exact iff_of_eq (congrArg Function.Bijective (funext key))

/-- Let `S : C ⥤ D` and `e : D ⥤ C` be functors with a natural map `η : X ⟶ e (S X)`, and let `ε : Z
⟶ S X` be a morphism. Let `Y` be an object such that `η` is an isomorphism at `Y`, and let `e` be
bijective on the morphisms `Z ⟶ (S Y)⟦n⟧`. Then `Y` belongs to `S.bijectiveOnTargets ε` if the
compositions of the morphisms `e (S X) ⟶ Y⟦n⟧` with `η : X ⟶ e (S X)` and with `e ε : e Z ⟶ e (S X)`
are bijections. -/
theorem Functor.bijectiveOnTargets_of_unit {S : C ⥤ D} [S.CommShift ℤ] {e : D ⥤ C} [e.CommShift ℤ]
    (η : 𝟭 C ⟶ S ⋙ e) [NatTrans.CommShift η ℤ] {X Y : C} {Z : D} (ε : Z ⟶ S.obj X)
    [IsIso (η.app Y)] (hY : e.bijectiveOnTargets (𝟙 (e.obj Z)) (S.obj Y))
    (h₁ : ∀ n : ℤ, Function.Bijective fun β : ShiftedHom (e.obj (S.obj X)) Y n => η.app X ≫ β)
    (h₂ : ∀ n : ℤ, Function.Bijective fun β : ShiftedHom (e.obj (S.obj X)) Y n => e.map ε ≫ β) :
    S.bijectiveOnTargets ε Y := fun n => by
  rw [bijectiveOnTargets_id_iff] at hY
  let t : Y ≅ e.obj (S.obj Y) := asIso (η.app Y)
  let u : Y⟦n⟧ ≅ (e.obj (S.obj Y))⟦n⟧ := (shiftFunctor C n).mapIso t
  -- `b α` is the preimage of `α` under the composition with `η`
  let b (α : ShiftedHom X Y n) : ShiftedHom (e.obj (S.obj X)) Y n := (α.map S).map e ≫ u.inv
  have hb (α : ShiftedHom X Y n) : η.app X ≫ b α = α := by
    have h := ShiftedHom.map_naturality α η
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.comp_map, ShiftedHom.id_map] at h
    exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq u).2 h.symm)
  have hb' : Function.Bijective b :=
    ((h₁ n).of_comp_iff' b).1 ((congrArg Function.Bijective (funext hb)).mpr Function.bijective_id)
  have key (α : ShiftedHom X Y n) : ShiftedHom.map (X := Z) (Y := S.obj Y) (ε ≫ α.map S) e =
      (e.map ε ≫ b α) ≫ u.hom := by
    rw [← ShiftedHom.mk₀_comp 0 rfl, ShiftedHom.map_comp _ _ (add_zero n), ShiftedHom.map_mk₀,
      ShiftedHom.mk₀_comp]
    simp [b]
  refine ((hY n).of_comp_iff' _).1 ?_
  exact (congrArg Function.Bijective (funext key)).mpr
    (u.homToEquiv.bijective.comp ((h₂ n).comp hb'))

end Squares

/-! ### Complexes of diagrams -/

section Comparison

variable {N : Type*} [PartialOrder N] {V : Type*} [Category* V] [Abelian V] {X : Type*}
  [Category* X] [Abelian X] [HasDerivedCategory.{w₁} V] [HasDerivedCategory.{w₂} X]
  [HasDerivedCategory.{w₃} (N ⥤ V)] [HasDerivedCategory.{w₄} (N ⥤ X)]

section Sources

variable (c : V ⥤ X) [c.Additive] [PreservesFiniteLimits c] [PreservesFiniteColimits c]

/-- The value at `J` commutes with an exact functor `c`: `c(M(J)) = (c M)(J)` for a complex of
diagrams `M`. -/
noncomputable def derivedEvaluationOnDiagrams (J : N) :
    derivedEvaluation V J ⋙ c.mapDerivedCategory ≅
      (c.onDiagrams N).mapDerivedCategory ⋙ derivedEvaluation X J :=
  Functor.mapDerivedCategoryCompIso ((evaluation N V).obj J) c ≪≫
    (Functor.mapDerivedCategoryCompIso (c.onDiagrams N) ((evaluation N X).obj J)).symm

instance (J : N) : NatTrans.CommShift (derivedEvaluationOnDiagrams c J).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    ((Functor.mapDerivedCategoryCompIso ((evaluation N V).obj J) c).hom ≫
      (Functor.mapDerivedCategoryCompIso (c.onDiagrams N) ((evaluation N X).obj J)).inv) ℤ)

variable {c}

/-- The map `c(M(J)) ⟶ Y(J)` that is given by a morphism `ε : c M ⟶ Y`. -/
noncomputable def derivedValueMap {M : DerivedCategory (N ⥤ V)} {Y : DerivedCategory (N ⥤ X)}
    (ε : (c.onDiagrams N).mapDerivedCategory.obj M ⟶ Y) (J : N) :
    c.mapDerivedCategory.obj ((derivedEvaluation V J).obj M) ⟶ (derivedEvaluation X J).obj Y :=
  (derivedEvaluationOnDiagrams c J).hom.app M ≫ (derivedEvaluation X J).map ε

/-- For the diagram that is induced from `J` by the complex `W` the comparison in the first variable
is the comparison at `J` for `W`. -/
theorem bijectiveOnSources_evaluationLeftAdjoint_iff {M' : DerivedCategory (N ⥤ V)}
    {Y : DerivedCategory (N ⥤ X)} (ε : (c.onDiagrams N).mapDerivedCategory.obj M' ⟶ Y) (J : N)
    (W : DerivedCategory V) :
    (c.onDiagrams N).mapDerivedCategory.bijectiveOnSources ε
        ((evaluationLeftAdjoint V J).mapDerivedCategory.obj W) ↔
      c.mapDerivedCategory.bijectiveOnSources (derivedValueMap ε J) W := by
  let e : (evaluationLeftAdjoint X J).mapDerivedCategory.obj (c.mapDerivedCategory.obj W) ≅
      (c.onDiagrams N).mapDerivedCategory.obj
        ((evaluationLeftAdjoint V J).mapDerivedCategory.obj W) :=
    (Functor.mapDerivedCategoryCompIso _ _).app W ≪≫
      (NatIso.mapDerivedCategory (c.onDiagramsInducedIso J)).app W ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).symm.app W
  refine (Functor.bijectiveOnSources_iff_of_iso (derivedEvaluationOnDiagrams c J) ε
    ((evaluationAdjunctionRight V J).mapDerivedCategory.bijectiveOnSources_obj W M')
    (ObjectProperty.prop_of_iso _ e
      ((evaluationAdjunctionRight X J).mapDerivedCategory.bijectiveOnSources_obj _ Y))).trans ?_
  exact ObjectProperty.prop_iff_of_iso _ (derivedEvaluationInduced le_rfl W).symm

/-- **Comparison in the first variable.** Let `ε : c M' ⟶ Y` be a morphism in the derived category
of diagrams on a finite partially ordered set. For a complex of diagrams `M` suppose that for all
`J` and all values `W = M(I)` the maps `Hom (W, M'(J)⟦n⟧) → Hom (c W, Y(J)⟦n⟧)`, given by `c` and
the value of `ε` at `J`, are bijective for all `n`. Then the maps `Hom (M, M'⟦n⟧) → Hom (c M, Y⟦n⟧)`
are bijective for all `n`. The complexes need not be bounded. -/
theorem bijectiveOnSources_onDiagrams [Finite N] {M M' : DerivedCategory (N ⥤ V)}
    {Y : DerivedCategory (N ⥤ X)} (ε : (c.onDiagrams N).mapDerivedCategory.obj M' ⟶ Y)
    (h : ∀ J I, c.mapDerivedCategory.bijectiveOnSources (derivedValueMap ε J)
      ((derivedEvaluation V I).obj M)) :
    (c.onDiagrams N).mapDerivedCategory.bijectiveOnSources ε M :=
  ObjectProperty.prop_of_induced _ fun J I =>
    (bijectiveOnSources_evaluationLeftAdjoint_iff ε J _).2 (h J I)

/-- **The criterion is sharp.** The comparison in the first variable holds for all complexes of
diagrams `M` if and only if the comparison at `J` holds for all `J` and all complexes `W`. -/
theorem forall_bijectiveOnSources_onDiagrams_iff [Finite N] {M' : DerivedCategory (N ⥤ V)}
    {Y : DerivedCategory (N ⥤ X)} (ε : (c.onDiagrams N).mapDerivedCategory.obj M' ⟶ Y) :
    (∀ M, (c.onDiagrams N).mapDerivedCategory.bijectiveOnSources ε M) ↔
      ∀ J W, c.mapDerivedCategory.bijectiveOnSources (derivedValueMap ε J) W :=
  ⟨fun h J W => (bijectiveOnSources_evaluationLeftAdjoint_iff ε J W).1 (h _),
    fun h _ => bijectiveOnSources_onDiagrams ε fun J _ => h J _⟩

/-- The comparison in the first variable for a bounded complex of diagrams `M`: it is enough to look
at the objects `W` of the abelian category `V`. -/
theorem bijectiveOnSources_onDiagrams_of_bounded [Finite N] {M M' : DerivedCategory (N ⥤ V)}
    (hM : DerivedCategory.TStructure.t.bounded M) {Y : DerivedCategory (N ⥤ X)}
    (ε : (c.onDiagrams N).mapDerivedCategory.obj M' ⟶ Y)
    (h : ∀ (J : N) (W : V), c.mapDerivedCategory.bijectiveOnSources (derivedValueMap ε J)
      ((DerivedCategory.singleFunctor V 0).obj W)) :
    (c.onDiagrams N).mapDerivedCategory.bijectiveOnSources ε M :=
  bijectiveOnSources_onDiagrams ε fun J _ => DerivedCategory.prop_of_homology _
    (DerivedCategory.bounded_mapDerivedCategory_obj _ hM) fun _ => h J _

end Sources

section Targets

variable {S : X ⥤ N ⥤ X} [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (η : Functor.const N ⟶ S)

/-- Let `S` be a functor from `X` to diagrams in `X`, with a natural map from the constant diagram
`F` to `S F`. This is the map `F ⟶ (S F)(I)`. -/
@[simps] def constToValue (I : N) : 𝟭 X ⟶ S ⋙ (evaluation N X).obj I where
  app F := (η.app F).app I
  naturality _ _ f := congrArg (fun φ => NatTrans.app φ I) (η.naturality f)

/-- The map `F ⟶ (S F)(I)` for the objects of the derived category. -/
noncomputable def derivedConstToValue (I : N) :
    𝟭 (DerivedCategory X) ⟶ S.mapDerivedCategory ⋙ derivedEvaluation X I :=
  (Functor.mapDerivedCategoryIdIso X).inv ≫ (constToValue η I).mapDerivedCategory ≫
    (Functor.mapDerivedCategoryCompIso S ((evaluation N X).obj I)).inv

instance (I : N) : NatTrans.CommShift (derivedConstToValue η I) ℤ := by
  unfold derivedConstToValue
  infer_instance

/-- The class of the objects `E` such that `S E` is the diagram coinduced from `I` by `E`: the map
`E ⟶ (S E)(J)` is an isomorphism for `J ≤ I`, and `(S E)(J) = 0` for the other `J`. -/
def IsCoinducedFrom (I : N) : ObjectProperty X := fun E =>
  (∀ J ≤ I, IsIso ((η.app E).app J)) ∧ ∀ J, ¬ J ≤ I → IsZero ((S.obj E).obj J)

omit [HasDerivedCategory.{w₂} X] [HasDerivedCategory.{w₄} (N ⥤ X)] [S.Additive]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S] in
theorem IsCoinducedFrom.isIso_unit_app {η : Functor.const N ⟶ S} {I : N} {E : X}
    (hE : IsCoinducedFrom η I E) :
    IsIso ((evaluationAdjunctionLeft X I).unit.app (S.obj E)) := by
  refine isIso_evaluationAdjunctionLeft_unit_app (fun J hJ => ?_) hE.2
  have h1 := hE.1 J hJ
  have h2 := hE.1 I le_rfl
  have h3 : (η.app E).app J ≫ (S.obj E).map (homOfLE hJ) = (η.app E).app I :=
    ((η.app E).naturality (homOfLE hJ)).symm.trans (Category.id_comp _)
  rw [← h3] at h2
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h2

/-- **Comparison in the second variable.** Let `ε : Z ⟶ S F` be a morphism in the derived category
of diagrams. Let `E` be a complex in `X` whose terms `K^i` satisfy: `S K^i` is coinduced from `I` by
`K^i`. If the compositions of the morphisms `(S F)(I) ⟶ E⟦n⟧` with `F ⟶ (S F)(I)` and with
`Z(I) ⟶ (S F)(I)` are bijections for all `n`, then the maps `Hom (F, E⟦n⟧) → Hom (Z, (S E)⟦n⟧)`,
`α ↦ S(α) ∘ ε`, are bijective for all `n`. The complex `E` need not be bounded. -/
theorem bijectiveOnTargets_of_isCoinducedFrom {F E : DerivedCategory X}
    {Z : DerivedCategory (N ⥤ X)} (ε : Z ⟶ S.mapDerivedCategory.obj F) {I : N}
    {K : CochainComplex X ℤ} (e : DerivedCategory.Q.obj K ≅ E)
    (hK : ∀ i, IsCoinducedFrom η I (K.X i))
    (h₁ : ∀ n : ℤ, Function.Bijective
      fun β : ShiftedHom ((derivedEvaluation X I).obj (S.mapDerivedCategory.obj F)) E n =>
        (derivedConstToValue η I).app F ≫ β)
    (h₂ : ∀ n : ℤ, Function.Bijective
      fun β : ShiftedHom ((derivedEvaluation X I).obj (S.mapDerivedCategory.obj F)) E n =>
        (derivedEvaluation X I).map ε ≫ β) :
    S.mapDerivedCategory.bijectiveOnTargets ε E := by
  let T := evaluationRightAdjoint X I
  let adj := evaluationAdjunctionLeft X I
  have h3 : IsIso ((derivedConstToValue η I).app E) := by
    refine (NatTrans.isIso_app_iff_of_iso _ e).1 ?_
    have : IsIso ((constToValue η I).mapDerivedCategory.app (DerivedCategory.Q.obj K)) :=
      NatTrans.isIso_mapDerivedCategory_app_Q_obj _ K fun i => (hK i).1 I le_rfl
    dsimp only [derivedConstToValue, NatTrans.comp_app]
    infer_instance
  let τ : S ⟶ (S ⋙ (evaluation N X).obj I) ⋙ T := Functor.whiskerLeft S adj.unit
  have h4 : IsIso (τ.mapDerivedCategory.app E) := by
    refine (NatTrans.isIso_app_iff_of_iso _ e).1 ?_
    exact NatTrans.isIso_mapDerivedCategory_app_Q_obj _ K fun i =>
      (hK i).isIso_unit_app
  let e' : T.mapDerivedCategory.obj ((S ⋙ (evaluation N X).obj I).mapDerivedCategory.obj E) ≅
      S.mapDerivedCategory.obj E :=
    (Functor.mapDerivedCategoryCompIso (S ⋙ (evaluation N X).obj I) T).app E ≪≫
      (asIso (τ.mapDerivedCategory.app E)).symm
  exact Functor.bijectiveOnTargets_of_unit (derivedConstToValue η I) ε
    (ObjectProperty.prop_of_iso _ e' (adj.mapDerivedCategory.bijectiveOnTargets_obj Z _)) h₁ h₂

end Targets

end Comparison

end CategoryTheory
