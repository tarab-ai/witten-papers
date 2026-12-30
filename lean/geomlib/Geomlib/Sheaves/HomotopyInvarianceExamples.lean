/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ClosedRestrictionExamples
import Geomlib.Sheaves.HomotopyInvariance
import Geomlib.Sheaves.OpenRestrictionExamples
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible

/-!
# Homotopy invariance, examples

* `ModuleSheaf.bijective_pullback_cylProj_map`: the inverse image under `E × [0, 1] ⟶ E` is fully
  faithful.
* `ModuleSheaf.bijective_extPullback_fst`: the projection `E × F ⟶ E` for a contractible space `F`,
  with constant coefficients.
* `ModuleSheaf.bijective_extPullback_toPoint`: the map from a contractible space to a point, with
  coefficients that need not be constant.
* `ModuleSheaf.ext_const_cube_eq_zero`: the cube `[0, 1]ᵐ` has no cohomology in positive degrees.
* `ModuleSheaf.Interval.openInterval`: the sheaf on `[0, 1]` that is `k` on `(0, 1)` and zero at the
  end points, as a kernel of the form `ModuleSheaf.restrictDiff`.
* `ModuleSheaf.Interval.nonempty_ext_openInterval_equiv`: its cohomology `H¹` is `k`.
* `ModuleSheaf.Interval.isEmpty_openInterval_iso_pullback`: so this sheaf is not an inverse image
  from a point, and in the theorem on homotopy invariance it is necessary that the coefficients on
  the cylinder are an inverse image.

For the computation of `H¹` let `k^{0, 1}` be the restriction of the constant sheaf to the end
points, extended by zero. A morphism `k ⟶ k^{0, 1}` comes from an endomorphism of the constant sheaf
`k` if and only if its values at `0` and at `1` are equal, and the difference of the two values can
be every element of `k`. Because `H¹([0, 1]; k) = 0`, it follows that `H¹` is `k`.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian

universe u

namespace ModuleSheaf

section General

variable {k : Type u} [Ring k]

/-- **Example** for `ModuleSheaf.bijective_extPullback_zero_iff`, the case `n = 0` of homotopy
invariance: the inverse image under `E × [0, 1] ⟶ E` is fully faithful. -/
theorem bijective_pullback_cylProj_map {E : TopCat.{u}} (F G : ModuleSheaf k E) :
    Function.Bijective ((pullback k (cylProj E)).map : (F ⟶ G) → _) :=
  (bijective_extPullback_zero_iff _ F G).1 (bijective_extPullback_cylProj F G 0)

/-! ### Contractible spaces -/

open scoped ContinuousMap in
/-- **Example** for `ModuleSheaf.bijective_extPullback_of_homotopyEquiv`: the projection
`E × F ⟶ E` for a contractible space `F`. -/
theorem bijective_extPullback_fst (E F : Type u) [TopologicalSpace E] [TopologicalSpace F]
    [ContractibleSpace F] (M N : ModuleCat.{u} k) (n : ℕ) :
    Function.Bijective (extPullback (TopCat.ofHom (X := E × F) (Y := E) .fst) :
      Ext.{u} ((const k (TopCat.of E)).obj M) ((const k (TopCat.of E)).obj N) n → _) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv F PUnit.{u + 1}
  exact bijective_extPullback_of_homotopyEquiv
    (((ContinuousMap.HomotopyEquiv.refl E).prodCongr e).trans
      (Homeomorph.prodPUnit E).toHomotopyEquiv)

variable {E : Type u} [TopologicalSpace E]

variable (E) in
/-- The map from `E` to the space with one point. -/
def toPoint : TopCat.of E ⟶ TopCat.of PUnit.{u + 1} :=
  TopCat.ofHom ⟨fun _ => PUnit.unit, by fun_prop⟩

/-- **Contractible spaces.** The inverse image of extensions under the map from a contractible space
to a point is bijective. -/
theorem bijective_extPullback_toPoint [ContractibleSpace E]
    (F G : ModuleSheaf k (TopCat.of PUnit.{u + 1})) (n : ℕ) :
    Function.Bijective (extPullback (toPoint E) : Ext.{u} F G n → _) := by
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic E
  let i : TopCat.of PUnit.{u + 1} ⟶ TopCat.of E := TopCat.ofHom ⟨fun _ => y, by fun_prop⟩
  let h : TopCat.of (TopCat.of E × TopCat.I.{u}) ⟶ TopCat.of E :=
    TopCat.ofHom ⟨fun p => H (TopCat.I.homeomorph p.2, p.1), by fun_prop⟩
  refine bijective_extPullback_of_homotopy (i := i) rfl h ?_ ?_ rfl F G n
  · ext x
    exact H.apply_zero x
  · ext x
    exact H.apply_one x

private theorem eq_zero_of_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f : A →+ B}
    (hf : Function.Surjective f) (h : ∀ a : A, a = 0) (b : B) : b = 0 := by
  obtain ⟨a, rfl⟩ := hf b
  rw [h a, map_zero]

/-- A contractible space has no cohomology in positive degrees with coefficients in the inverse
image of a sheaf on a point. -/
theorem ext_const_pullback_eq_zero [ContractibleSpace E]
    (G : ModuleSheaf k (TopCat.of PUnit.{u + 1})) {n : ℕ} (hn : n ≠ 0)
    (a : Ext.{u} ((const k (TopCat.of E)).obj (.of k k)) ((pullback k (toPoint E)).obj G) n) :
    a = 0 := by
  obtain ⟨b, hb⟩ := Ext.exists_isoRel ((constPullbackIso k (toPoint E)).app (.of k k)).symm
    (Iso.refl _) a
  refine hb.eq_zero_iff.2 (eq_zero_of_surjective (bijective_extPullback_toPoint _ G n).2 ?_ b)
  exact ext_const_eq_zero_of_forall_eq_top PUnit.unit
    (fun U hU => Opens.ext (Set.eq_univ_of_forall fun _ => hU)) hn

end General

/-- **The cube** `[0, 1]ᵐ` has no cohomology in positive degrees. -/
theorem ext_const_cube_eq_zero {k : Type} [Ring k] (m : ℕ) {M : ModuleCat.{0} k} {n : ℕ}
    (hn : n ≠ 0) (a : Ext.{0} ((const k (TopCat.of (Set.Icc (0 : Fin m → ℝ) 1))).obj (.of k k))
      ((const k (TopCat.of (Set.Icc (0 : Fin m → ℝ) 1))).obj M) n) : a = 0 :=
  have : ContractibleSpace (Set.Icc (0 : Fin m → ℝ) 1) :=
    (convex_Icc (0 : Fin m → ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  ext_const_eq_zero_of_contractibleSpace hn a

/-! ### The constant sheaf on the open interval -/

namespace Interval

variable (k : Type) [Ring k]

/-- The interval `[0, 1]`. -/
abbrev I : TopCat.{0} := TopCat.of unitInterval

/-- The closed subset `{t}`. -/
def pt (t : unitInterval) : Closeds I := ⟨{t}, isClosed_singleton⟩

/-- The closed subset `{0, 1}`. -/
def ends : Closeds I := pt 1 ⊔ pt 0

theorem zero_mem_ends : (0 : unitInterval) ∈ ends := Or.inr rfl

theorem one_mem_ends : (1 : unitInterval) ∈ ends := Or.inl rfl

/-- The constant sheaf `k` on `[0, 1]`. -/
noncomputable abbrev kI : ModuleSheaf k I := (const k I).obj (.of k k)

/-- The sheaf on `[0, 1]` that is `k` on `(0, 1)` and zero at the end points: the kernel of
`k ⟶ k^{0, 1}`. -/
noncomputable def openInterval : ModuleSheaf k I :=
  (restrictDiff k (le_top : ends ≤ ⊤)).obj (kI k)

variable {k}

/-- The stalks of `openInterval k` at the points of `(0, 1)` are `k`. -/
theorem nonempty_stalk_openInterval_iso {t : unitInterval} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    Nonempty ((stalk k (X := I) t).obj (openInterval k) ≅ .of k k) := by
  have h1 := isIso_stalk_restrictDiffι (k := k) (le_top : ends ≤ ⊤) (kI k) (x := t) (by
    rintro (h | h)
    exacts [h₁ h, h₀ h])
  have h2 := isIso_stalk_toRestrictClosed (k := k) ⊤ (kI k) (x := t) trivial
  exact ⟨@asIso _ _ _ _ _ h1 ≪≫ (@asIso _ _ _ _ _ h2).symm ≪≫
    (constStalkIso k (X := I) t).app (.of k k)⟩

/-- The stalks of `openInterval k` at the end points are zero. -/
theorem isZero_stalk_openInterval {t : unitInterval} (h : t = 0 ∨ t = 1) :
    IsZero ((stalk k (X := I) t).obj (openInterval k)) :=
  supportedOn_restrictDiff (le_top : ends ≤ ⊤) (kI k) t fun h' => h'.2 h.symm

private theorem map_eq_zero_iff_of_iso {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms D] {F G : C ⥤ D} (α : F ≅ G) {A B : C} (φ : A ⟶ B) :
    F.map φ = 0 ↔ G.map φ = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← NatIso.naturality_1 α, h, zero_comp, comp_zero]
  · rw [← NatIso.naturality_2 α, h, zero_comp, comp_zero]

private theorem comp_comp_eq_zero_iff {C : Type*} [Category* C] [Preadditive C] {A B D E : C}
    (a : A ⟶ B) [IsIso a] (s : B ⟶ D) (r : D ⟶ E) [IsIso r] : a ≫ s ≫ r = 0 ↔ s = 0 :=
  (Preadditive.IsIso.comp_left_eq_zero _ _).trans (Preadditive.IsIso.comp_right_eq_zero _ _)

private theorem comp_map_comp {C : Type*} [Category* C] {A B D E : C} {a : A ⟶ B} {g : A ⟶ A}
    {g' : B ⟶ B} (h : g ≫ a = a ≫ g') (s : B ⟶ D) (r : D ⟶ E) :
    a ≫ (g' ≫ s) ≫ r = g ≫ a ≫ s ≫ r := by
  rw [reassoc_of% h, Category.assoc]

/-- The inverse image of a morphism is zero if and only if the morphism is zero on the stalks at the
points of the image. -/
private theorem pullback_map_eq_zero_iff {k : Type u} [Ring k] {X Y : TopCat.{u}} (f : X ⟶ Y)
    {F G : ModuleSheaf k Y} (φ : F ⟶ G) :
    (pullback k f).map φ = 0 ↔ ∀ x : X, (stalk k (f x)).map φ = 0 := by
  have h (x : X) : (stalk k x).map ((pullback k f).map φ) = 0 ↔ (stalk k (f x)).map φ = 0 :=
    map_eq_zero_iff_of_iso (pullbackStalkIso k f x) φ
  refine ⟨fun h1 x => (h x).1 (by rw [h1, Functor.map_zero]), fun h1 => ?_⟩
  exact hom_ext_stalk fun x => ((h x).2 (h1 x)).trans (Functor.map_zero _ _ _).symm

theorem contractibleSpace_unitInterval : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩

/-- An endomorphism of the constant sheaf that is zero at one point is zero at every point. -/
theorem stalk_map_eq_zero {ψ : kI k ⟶ kI k} {s : unitInterval}
    (h : (stalk k (X := I) s).map ψ = 0) (t : unitInterval) : (stalk k (X := I) t).map ψ = 0 := by
  have := contractibleSpace_unitInterval
  let i (t : unitInterval) : TopCat.of PUnit.{1} ⟶ I := TopCat.ofHom (.const _ t)
  have h1 (t : unitInterval) :
      extPullback (i t) (Ext.mk₀ ψ) = 0 ↔ (stalk k (X := I) t).map ψ = 0 := by
    rw [extPullback_mk₀, Ext.mk₀_eq_zero_iff, pullback_map_eq_zero_iff]
    exact ⟨fun h => h PUnit.unit, fun h _ => h⟩
  rw [← h1] at h ⊢
  exact (extPullback_const_eq_zero_iff_of_homotopic (f₀ := i s) (f₁ := i t)
    (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined s t)) _).1 h

/-- The restriction `k ⟶ k^{0, 1}`. -/
noncomputable def toEnds : kI k ⟶ (restrictClosed k ends).obj (kI k) :=
  (toRestrictClosed k ends).app (kI k)

theorem isIso_stalk_toEnds {t : unitInterval} (h : t ∈ ends) :
    IsIso ((stalk k (X := I) t).map (toEnds (k := k))) :=
  isIso_stalk_toRestrictClosed ends (kI k) h

/-- The value at an end point `t` of a morphism `k ⟶ k^{0, 1}`, a linear map `k ⟶ k`. -/
noncomputable def value {t : unitInterval} (h : t ∈ ends) :
    (kI k ⟶ (restrictClosed k ends).obj (kI k)) →+ (ModuleCat.of k k ⟶ ModuleCat.of k k) :=
  haveI := isIso_stalk_toEnds (k := k) h
  AddMonoidHom.mk' (fun φ => (constStalkIso k (X := I) t).inv.app (.of k k) ≫
    (stalk k (X := I) t).map φ ≫ inv ((stalk k (X := I) t).map (toEnds (k := k))) ≫
      (constStalkIso k (X := I) t).hom.app (.of k k)) fun φ φ' => by
    simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

section Value

variable {t : unitInterval} (h : t ∈ ends) (φ : kI k ⟶ (restrictClosed k ends).obj (kI k))

theorem value_eq_zero_iff : value h φ = 0 ↔ (stalk k (X := I) t).map φ = 0 := by
  have := isIso_stalk_toEnds (k := k) h
  exact comp_comp_eq_zero_iff ((constStalkIso k (X := I) t).inv.app (.of k k))
    ((stalk k (X := I) t).map φ) (inv ((stalk k (X := I) t).map (toEnds (k := k))) ≫
      (constStalkIso k (X := I) t).hom.app (.of k k))

theorem value_toEnds : value h (toEnds (k := k)) = 𝟙 _ := by
  have := isIso_stalk_toEnds (k := k) h
  refine (congrArg ((constStalkIso k (X := I) t).inv.app (.of k k) ≫ ·)
    (IsIso.hom_inv_id_assoc ((stalk k (X := I) t).map toEnds) _)).trans ?_
  exact (constStalkIso k (X := I) t).inv_hom_id_app _

theorem value_map_comp (g : ModuleCat.of k k ⟶ ModuleCat.of k k) :
    value h ((const k I).map g ≫ φ) = g ≫ value h φ := by
  have := isIso_stalk_toEnds (k := k) h
  refine Eq.trans ?_ (comp_map_comp ((constStalkIso k (X := I) t).inv.naturality g)
    ((stalk k (X := I) t).map φ) _)
  exact congrArg (fun x => (constStalkIso k (X := I) t).inv.app (.of k k) ≫ x ≫ _)
    ((stalk k (X := I) t).map_comp _ _)

/-- The value at `t` is zero if the composition with the restriction to a closed subset that
contains `t` is zero. -/
theorem value_eq_zero_of_comp_eq_zero {Z : Closeds I} (hZ : Z ≤ ends) (ht : t ∈ Z)
    (hφ : φ ≫ (restrictClosedMap k hZ).app (kI k) = 0) : value h φ = 0 := by
  have h1 := isIso_stalk_restrictClosedMap (k := k) hZ (kI k) (x := t) fun _ => ht
  rw [value_eq_zero_iff, ← Preadditive.IsIso.comp_right_eq_zero _
    ((stalk k (X := I) t).map ((restrictClosedMap k hZ).app (kI k))), ← Functor.map_comp, hφ,
    Functor.map_zero]

end Value

theorem pt_zero_le : pt 0 ≤ ends := le_sup_right

theorem pt_one_le : pt 1 ≤ ends := le_sup_left

/-- The morphism `k ⟶ k^{1}`, extended to `k^{0, 1}` by `0` at the point `0`. By excision `k^{1}` is
the kernel of `k^{0, 1} ⟶ k^{0}`. -/
private theorem exists_comp_restrictClosedMap :
    ∃ φ : kI k ⟶ (restrictClosed k ends).obj (kI k),
      φ ≫ (restrictClosedMap k pt_zero_le).app (kI k) = 0 ∧
        φ ≫ (restrictClosedMap k pt_one_le).app (kI k) =
          (toRestrictClosed k (pt 1)).app (kI k) := by
  have h1 : IsIso ((restrictDiffι k (inf_le_left : pt 1 ⊓ pt 0 ≤ pt 1)).app (kI k)) := by
    rw [isIso_iff_stalk]
    refine fun x => isIso_stalk_restrictDiffι _ _ ?_
    rintro ⟨h, h'⟩
    exact zero_ne_one (h'.symm.trans h)
  let e := restrictDiffMap k pt_zero_le (inf_le_left : pt 1 ⊓ pt 0 ≤ pt 1) pt_one_le inf_le_right
  have h2 : IsIso (e.app (kI k)) :=
    have : IsIso e := isIso_restrictDiffMap_sup_inf (pt 1) (pt 0)
    inferInstance
  have h3 : e.app (kI k) ≫ (restrictDiffι k (inf_le_left : pt 1 ⊓ pt 0 ≤ pt 1)).app (kI k) =
      (restrictDiffι k pt_zero_le).app (kI k) ≫ (restrictClosedMap k pt_one_le).app (kI k) :=
    congr_app (restrictDiffMap_comp_ι (k := k) pt_zero_le (inf_le_left : pt 1 ⊓ pt 0 ≤ pt 1)
      pt_one_le inf_le_right) (kI k)
  let r : kI k ⟶ (restrictClosed k (pt 1)).obj (kI k) := (toRestrictClosed k (pt 1)).app (kI k)
  refine ⟨r ≫ inv ((restrictDiffι k (inf_le_left : pt 1 ⊓ pt 0 ≤ pt 1)).app (kI k)) ≫
    inv (e.app (kI k)) ≫ (restrictDiffι k pt_zero_le).app (kI k), ?_, ?_⟩
  · simp only [Category.assoc, restrictDiffι_comp_restrictClosedMap, comp_zero]
  · simp only [Category.assoc, ← h3, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id]
    exact Category.comp_id _

/-- There is a morphism `k ⟶ k^{0, 1}` with the value `0` at `0` and the value `1` at `1`. -/
theorem exists_value : ∃ φ : kI k ⟶ (restrictClosed k ends).obj (kI k),
    value zero_mem_ends φ = 0 ∧ value one_mem_ends φ = 𝟙 _ := by
  obtain ⟨φ, h₀, h₁⟩ := exists_comp_restrictClosedMap (k := k)
  refine ⟨φ, value_eq_zero_of_comp_eq_zero _ φ pt_zero_le rfl h₀, ?_⟩
  rw [← sub_eq_zero, ← value_toEnds one_mem_ends, ← map_sub]
  refine value_eq_zero_of_comp_eq_zero _ _ pt_one_le rfl ?_
  rw [Preadditive.sub_comp, h₁, sub_eq_zero]
  exact (toRestrictClosed_restrictClosedMap pt_one_le (kI k)).symm

/-- A morphism `k ⟶ k^{0, 1}` comes from an endomorphism of the constant sheaf if and only if it has
the same value at both end points. -/
theorem exists_comp_toEnds_iff (φ : kI k ⟶ (restrictClosed k ends).obj (kI k)) :
    (∃ ψ : kI k ⟶ kI k, ψ ≫ toEnds = φ) ↔ value zero_mem_ends φ = value one_mem_ends φ := by
  constructor
  · rintro ⟨ψ, rfl⟩
    have h1 (t : unitInterval) (ht : t ∈ ends) (ψ : kI k ⟶ kI k) :
        value ht (ψ ≫ toEnds) = 0 ↔ (stalk k (X := I) t).map ψ = 0 := by
      have := isIso_stalk_toEnds (k := k) ht
      rw [value_eq_zero_iff, Functor.map_comp, Preadditive.IsIso.comp_right_eq_zero]
    let g := value zero_mem_ends (ψ ≫ toEnds)
    have h2 (t : unitInterval) (ht : t ∈ ends) :
        value ht ((ψ - (const k I).map g) ≫ toEnds) = value ht (ψ ≫ toEnds) - g := by
      rw [Preadditive.sub_comp, map_sub, value_map_comp, value_toEnds, Category.comp_id]
    have h3 : (stalk k (X := I) 0).map (ψ - (const k I).map g) = 0 := by
      rw [← h1 0 zero_mem_ends, h2, sub_self]
    have h4 := (h1 1 one_mem_ends _).2 (stalk_map_eq_zero h3 1)
    rw [h2, sub_eq_zero] at h4
    exact h4.symm
  · intro h
    refine ⟨(const k I).map (value zero_mem_ends φ), ?_⟩
    rw [← sub_eq_zero]
    refine hom_ext_stalk fun t => ?_
    rw [Functor.map_zero]
    by_cases ht : t ∈ ends
    · rw [← value_eq_zero_iff ht, map_sub, value_map_comp, value_toEnds, Category.comp_id,
        sub_eq_zero]
      rcases ht with ht | ht
      · obtain rfl : t = 1 := ht
        exact h
      · obtain rfl : t = 0 := ht
        rfl
    · exact (supportedOn_restrictClosed ends (kI k) t ht).eq_of_tgt _ _

private theorem nonempty_equiv_of_ker {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {f : A →+ B} {g : A →+ C} (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ∀ a, f a = 0 ↔ g a = 0) : Nonempty (B ≃+ C) := by
  have h1 : f.ker = g.ker := by
    ext a
    exact h a
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq h1).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg))⟩

/-- Let `S` be a short exact sequence with `Ext¹(P, S.X₂) = 0`. Then `Ext¹(P, S.X₁)` is the cokernel
of `Hom(P, S.X₂) → Hom(P, S.X₃)`. -/
private theorem nonempty_ext_one_equiv {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C]
    {S : ShortComplex C} (hS : S.ShortExact) {P : C} (h : ∀ a : Ext.{0} P S.X₂ 1, a = 0) {A : Type*}
    [AddCommGroup A] {g : (P ⟶ S.X₃) →+ A} (hg : Function.Surjective g)
    (hk : ∀ φ, (∃ ψ : P ⟶ S.X₂, ψ ≫ S.g = φ) ↔ g φ = 0) : Nonempty (Ext.{0} P S.X₁ 1 ≃+ A) := by
  let δ : (P ⟶ S.X₃) →+ Ext.{0} P S.X₁ 1 :=
    AddMonoidHom.mk' (fun φ => (Ext.mk₀ φ).comp hS.extClass (zero_add 1)) fun φ φ' => by
      rw [Ext.mk₀_add, Ext.add_comp]
  refine nonempty_equiv_of_ker (f := δ) (fun a => ?_) hg fun φ => (Iff.symm ?_).trans (hk φ)
  · obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ P hS a (h _) rfl
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
    exact ⟨φ, hb⟩
  · constructor
    · rintro ⟨ψ, rfl⟩
      change (Ext.mk₀ (ψ ≫ S.g)).comp hS.extClass (zero_add 1) = 0
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
    · intro h1
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ P hS (Ext.mk₀ φ) (zero_add 1) h1
      obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
      rw [Ext.mk₀_comp_mk₀] at hb
      exact ⟨ψ, (Ext.mk₀_bijective _ _).1 hb⟩

/-- The difference of the values at the end points. -/
noncomputable def difference : (kI k ⟶ (restrictClosed k ends).obj (kI k)) →+ k :=
  AddMonoidHom.mk' (fun φ => (value one_mem_ends φ - value zero_mem_ends φ).hom (1 : k))
    fun φ φ' => by
      simp only [map_add, ModuleCat.hom_sub, ModuleCat.hom_add, LinearMap.sub_apply,
        LinearMap.add_apply]
      abel

theorem difference_eq_zero_iff (φ : kI k ⟶ (restrictClosed k ends).obj (kI k)) :
    difference φ = 0 ↔ value zero_mem_ends φ = value one_mem_ends φ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (sub_eq_zero.1 (ModuleCat.hom_ext (LinearMap.ext_ring ?_))).symm
    exact h
  · change (value one_mem_ends φ - value zero_mem_ends φ).hom (1 : k) = 0
    rw [h, sub_self]
    rfl

theorem surjective_difference : Function.Surjective (difference (k := k)) := fun c => by
  obtain ⟨φ, h₀, h₁⟩ := exists_value (k := k)
  let g : ModuleCat.of k k ⟶ ModuleCat.of k k := ModuleCat.ofHom (LinearMap.toSpanSingleton k k c)
  refine ⟨(const k I).map g ≫ φ, ?_⟩
  change (value one_mem_ends _ - value zero_mem_ends _).hom (1 : k) = c
  rw [value_map_comp, value_map_comp, h₀, h₁, Category.comp_id, comp_zero, sub_zero]
  exact LinearMap.toSpanSingleton_apply_one _ _ c

private theorem exists_comp_iff {C : Type*} [Category* C] {P Q R : C} {a : P ⟶ Q} (ha : IsIso a)
    {g : Q ⟶ R} {t : P ⟶ R} (h : a ≫ g = t) (φ : P ⟶ R) :
    (∃ χ : P ⟶ Q, χ ≫ g = φ) ↔ ∃ ψ : P ⟶ P, ψ ≫ t = φ := by
  subst h
  refine ⟨fun ⟨χ, h⟩ => ⟨χ ≫ inv a, by simpa using h⟩, fun ⟨ψ, h⟩ => ⟨ψ ≫ a, by simpa using h⟩⟩

private theorem ext_one_restrictClosed_top_eq_zero
    (a : Ext.{0} (kI k) ((restrictClosed k (⊤ : Closeds I)).obj (kI k)) 1) : a = 0 := by
  have := contractibleSpace_unitInterval
  have h1 := isIso_toRestrictClosed_top (kI k)
  obtain ⟨b, hb⟩ := Ext.exists_isoRel (Iso.refl _) (@asIso _ _ _ _ _ h1).symm a
  exact hb.eq_zero_iff.2 (ext_const_eq_zero_of_contractibleSpace one_ne_zero b)

/-- **`H¹` of the sheaf `k` on the open interval, extended by zero to `[0, 1]`, is `k`.** -/
theorem nonempty_ext_openInterval_equiv : Nonempty (Ext.{0} (kI k) (openInterval k) 1 ≃+ k) :=
  nonempty_ext_one_equiv (shortExact_restrictDiffSequence (le_top : ends ≤ ⊤) (kI k))
    ext_one_restrictClosed_top_eq_zero surjective_difference fun φ =>
      (exists_comp_iff (isIso_toRestrictClosed_top (kI k))
        (toRestrictClosed_restrictClosedMap (le_top : ends ≤ ⊤) (kI k)) φ).trans
          ((exists_comp_toEnds_iff φ).trans (difference_eq_zero_iff φ).symm)

/-- The sheaf `openInterval k` is not the inverse image of a sheaf on a point, if `k` is not zero.
So one cannot omit in `ModuleSheaf.bijective_extPullback_cylProj` that the coefficients on the
cylinder are an inverse image. -/
theorem isEmpty_openInterval_iso_pullback [Nontrivial k]
    (G : ModuleSheaf k (TopCat.of PUnit.{1})) :
    IsEmpty (openInterval k ≅ (pullback k (toPoint unitInterval)).obj G) := by
  refine ⟨fun e => ?_⟩
  have := contractibleSpace_unitInterval
  obtain ⟨e'⟩ := nonempty_ext_openInterval_equiv (k := k)
  have h (a : Ext.{0} (kI k) (openInterval k) 1) : a = 0 := by
    obtain ⟨b, hb⟩ := Ext.exists_isoRel (Iso.refl _) e a
    exact hb.eq_zero_iff.2 (ext_const_pullback_eq_zero G one_ne_zero b)
  exact one_ne_zero (α := k) (by rw [← e'.apply_symm_apply 1, h (e'.symm 1), map_zero])

end Interval

end ModuleSheaf
