/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.SheafPullback

/-!
# The restriction of a sheaf to a closed subset

Let `Z` be a closed subset of a space `X`, with the inclusion `i`, and let `F` be a sheaf of
`k`-modules on `X`. The sheaf `F^Z = i_* i⁻¹ F` has the stalks of `F` at the points of `Z` and is
zero outside. It is an exact functor of `F` and a contravariant functor of `Z`. For closed subsets
`Z' ⊆ Z` the kernel of `F^Z ⟶ F^{Z'}` has the stalks of `F` at the points of `Z \ Z'` and is zero
outside. It depends only on the set `Z \ Z'`.

## Main definitions

* `ModuleSheaf.restrictClosed k Z`: the functor `F ↦ F^Z`, with the map `toRestrictClosed k Z`
  from the identity.
* `ModuleSheaf.restrictClosedMap`, `ModuleSheaf.restrictClosedFunctor`: the maps `F^Z ⟶ F^{Z'}`.
* `ModuleSheaf.restrictDiff k h`: the kernel of `F^Z ⟶ F^{Z'}`, as a functor of `F`.
* `ModuleSheaf.restrictDiffMap`: the maps between these kernels.

## Main results

* `ModuleSheaf.isIso_stalk_toRestrictClosed`, `ModuleSheaf.supportedOn_restrictClosed`: the stalks
  of `F^Z`.
* `ModuleSheaf.existsUnique_toRestrictClosed_comp`: the map `F ⟶ F^Z` is universal for the maps to
  sheaves that are zero outside `Z`.
* `ModuleSheaf.exists_pullback_restrictClosed_iso`: the inverse image of `F^Z` under `f` is
  `(f⁻¹ F)^{f⁻¹ Z}`.
* `ModuleSheaf.shortExact_restrictDiffSequence`, `ModuleSheaf.isIso_restrictDiffMap`: the kernel of
  `F^Z ⟶ F^{Z'}` and its dependence on `Z` and `Z'`.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology

universe u

namespace ModuleSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}} {S : Type u} [TopologicalSpace S]

/-! ### The restriction to a closed subset, extended by zero -/

/-- The inclusion of a closed subset. -/
def closedIncl (Z : Closeds X) : TopCat.of Z ⟶ X := TopCat.ofHom ⟨Subtype.val, by fun_prop⟩

theorem isClosedEmbedding_closedIncl (Z : Closeds X) : IsClosedEmbedding (closedIncl Z) :=
  Z.isClosed.isClosedEmbedding_subtypeVal

theorem range_closedIncl (Z : Closeds X) : Set.range (closedIncl Z) = Z := Subtype.range_val

instance (Z : Closeds (TopCat.of S)) : PreservesFiniteColimits (pushforward k (closedIncl Z)) :=
  preservesFiniteColimits_pushforward k (isClosedEmbedding_closedIncl Z)

variable (k) in
/-- The restriction `F^Z` of a sheaf `F` to the closed subset `Z`, extended by zero. -/
noncomputable def restrictClosed (Z : Closeds X) : ModuleSheaf k X ⥤ ModuleSheaf k X :=
  pullback k (closedIncl Z) ⋙ pushforward k (closedIncl Z)

instance (Z : Closeds (TopCat.of S)) : PreservesFiniteLimits (restrictClosed k Z) :=
  comp_preservesFiniteLimits (pullback k (closedIncl Z)) (pushforward k (closedIncl Z))

instance (Z : Closeds (TopCat.of S)) : PreservesFiniteColimits (restrictClosed k Z) :=
  comp_preservesFiniteColimits (pullback k (closedIncl Z)) (pushforward k (closedIncl Z))

instance (Z : Closeds (TopCat.of S)) : (restrictClosed k Z).Additive :=
  Functor.additive_of_preserves_binary_products _

variable (k) in
/-- The restriction map `F ⟶ F^Z`. -/
noncomputable def toRestrictClosed (Z : Closeds X) : 𝟭 (ModuleSheaf k X) ⟶ restrictClosed k Z :=
  (adj k (closedIncl Z)).unit

theorem supportedOn_restrictClosed (Z : Closeds X) (F : ModuleSheaf k X) :
    supportedOn k (Z : Set X) ((restrictClosed k Z).obj F) := by
  have h := supportedOn_pushforward (isClosedEmbedding_closedIncl Z)
    ((pullback k (closedIncl Z)).obj F)
  rwa [range_closedIncl] at h

theorem isIso_stalk_toRestrictClosed (Z : Closeds X) (F : ModuleSheaf k X) {x : X} (hx : x ∈ Z) :
    IsIso ((stalk k x).map ((toRestrictClosed k Z).app F)) :=
  isIso_stalk_unit_app (isClosedEmbedding_closedIncl Z) F ⟨x, hx⟩

instance (Z : Closeds (TopCat.of S)) (F : ModuleSheaf k (TopCat.of S)) :
    Epi ((toRestrictClosed k Z).app F) := by
  rw [epi_iff_stalk]
  intro x
  by_cases hx : x ∈ Z
  · have := isIso_stalk_toRestrictClosed Z F hx
    infer_instance
  · exact ⟨fun _ _ _ => (supportedOn_restrictClosed Z F x hx).eq_of_src _ _⟩

theorem isIso_toRestrictClosed_app {Z : Closeds X} {F : ModuleSheaf k X}
    (hF : supportedOn k (Z : Set X) F) : IsIso ((toRestrictClosed k Z).app F) :=
  isIso_unit_app (isClosedEmbedding_closedIncl Z) (by rwa [range_closedIncl])

theorem isIso_toRestrictClosed_iff (Z : Closeds X) (F : ModuleSheaf k X) :
    IsIso ((toRestrictClosed k Z).app F) ↔ supportedOn k (Z : Set X) F :=
  ⟨fun _ => (supportedOn k _).prop_of_iso (asIso ((toRestrictClosed k Z).app F)).symm
    (supportedOn_restrictClosed Z F), isIso_toRestrictClosed_app⟩

@[reassoc]
theorem toRestrictClosed_naturality (Z : Closeds X) {F G : ModuleSheaf k X} (φ : F ⟶ G) :
    (toRestrictClosed k Z).app F ≫ (restrictClosed k Z).map φ = φ ≫ (toRestrictClosed k Z).app G :=
  ((toRestrictClosed k Z).naturality φ).symm

/-- The map `F ⟶ F^Z` is universal for the maps to sheaves supported on `Z`. -/
theorem existsUnique_toRestrictClosed_comp {Z : Closeds X} {F G : ModuleSheaf k X}
    (hG : supportedOn k (Z : Set X) G) (φ : F ⟶ G) :
    ∃! ψ : (restrictClosed k Z).obj F ⟶ G, (toRestrictClosed k Z).app F ≫ ψ = φ := by
  have := isIso_toRestrictClosed_app hG
  refine existsUnique_of_exists_of_unique
    ⟨(restrictClosed k Z).map φ ≫ inv ((toRestrictClosed k Z).app G), ?_⟩ fun ψ ψ' h h' => ?_
  · refine (toRestrictClosed_naturality_assoc Z φ _).trans ?_
    exact (congrArg (φ ≫ ·) (IsIso.hom_inv_id _)).trans (Category.comp_id φ)
  · rw [← cancel_epi ((toRestrictClosed k Z).app F), h, h']

variable (k) in
/-- The restriction `F^Z ⟶ F^{Z'}` for `Z' ⊆ Z`. -/
noncomputable def restrictClosedMap {Z Z' : Closeds X} (h : Z' ≤ Z) :
    restrictClosed k Z ⟶ restrictClosed k Z' where
  app F := (existsUnique_toRestrictClosed_comp (supportedOn_mono h _
    (supportedOn_restrictClosed Z' F)) ((toRestrictClosed k Z').app F)).choose
  naturality F G φ := by
    have h1 (F : ModuleSheaf k X) := (existsUnique_toRestrictClosed_comp (supportedOn_mono h _
      (supportedOn_restrictClosed Z' F)) ((toRestrictClosed k Z').app F)).choose_spec.1
    rw [← cancel_epi ((toRestrictClosed k Z).app F)]
    refine (toRestrictClosed_naturality_assoc Z φ _).trans ((congrArg (φ ≫ ·) (h1 G)).trans ?_)
    refine (toRestrictClosed_naturality Z' φ).symm.trans ?_
    exact (congrArg (· ≫ (restrictClosed k Z').map φ) (h1 F)).symm.trans (Category.assoc _ _ _)

@[reassoc (attr := simp)]
theorem toRestrictClosed_restrictClosedMap {Z Z' : Closeds X} (h : Z' ≤ Z) (F : ModuleSheaf k X) :
    (toRestrictClosed k Z).app F ≫ (restrictClosedMap k h).app F = (toRestrictClosed k Z').app F :=
  (existsUnique_toRestrictClosed_comp (supportedOn_mono h _
    (supportedOn_restrictClosed Z' F)) ((toRestrictClosed k Z').app F)).choose_spec.1

/-- There is exactly one map `F^Z ⟶ F^{Z'}` under `F`. -/
theorem eq_restrictClosedMap_app {Z Z' : Closeds X} (h : Z' ≤ Z) {F : ModuleSheaf k X}
    {φ : (restrictClosed k Z).obj F ⟶ (restrictClosed k Z').obj F}
    (hφ : (toRestrictClosed k Z).app F ≫ φ = (toRestrictClosed k Z').app F) :
    φ = (restrictClosedMap k h).app F := by
  rw [← cancel_epi ((toRestrictClosed k Z).app F), hφ, toRestrictClosed_restrictClosedMap]

instance {Z Z' : Closeds (TopCat.of S)} (h : Z' ≤ Z) (F : ModuleSheaf k (TopCat.of S)) :
    Epi ((restrictClosedMap k h).app F) := by
  have : Epi ((toRestrictClosed k Z).app F ≫ (restrictClosedMap k h).app F) := by
    rw [toRestrictClosed_restrictClosedMap]
    infer_instance
  exact epi_of_epi ((toRestrictClosed k Z).app F) _

theorem isIso_stalk_restrictClosedMap {Z Z' : Closeds X} (h : Z' ≤ Z) (F : ModuleSheaf k X) {x : X}
    (hx : x ∈ Z → x ∈ Z') : IsIso ((stalk k x).map ((restrictClosedMap k h).app F)) := by
  by_cases hZ : x ∈ Z
  · have := isIso_stalk_toRestrictClosed Z F hZ
    have h1 : IsIso ((stalk k x).map ((toRestrictClosed k Z).app F) ≫
        (stalk k x).map ((restrictClosedMap k h).app F)) := by
      rw [← Functor.map_comp, toRestrictClosed_restrictClosedMap]
      exact isIso_stalk_toRestrictClosed Z' F (hx hZ)
    exact IsIso.of_isIso_comp_left ((stalk k x).map ((toRestrictClosed k Z).app F)) _
  · exact (supportedOn_restrictClosed Z F x hZ).isIso
      (supportedOn_restrictClosed Z' F x fun h' => hZ (h h')) _

theorem restrictClosedMap_refl (Z : Closeds X) : restrictClosedMap k (le_refl Z) = 𝟙 _ := by
  ext F : 2
  exact (eq_restrictClosedMap_app _ (Category.comp_id _)).symm

@[reassoc]
theorem restrictClosedMap_comp {Z Z' Z'' : Closeds X} (h : Z' ≤ Z) (h' : Z'' ≤ Z') :
    restrictClosedMap k h ≫ restrictClosedMap k h' = restrictClosedMap k (h'.trans h) := by
  ext F : 2
  refine eq_restrictClosedMap_app _ ?_
  exact (toRestrictClosed_restrictClosedMap_assoc h F _).trans
    (toRestrictClosed_restrictClosedMap h' F)

variable (k X) in
/-- The restriction `F^Z` as a functor of `Z` and `F`, contravariant in `Z`. -/
noncomputable def restrictClosedFunctor :
    (Closeds X)ᵒᵖ ⥤ ModuleSheaf k X ⥤ ModuleSheaf k X where
  obj Z := restrictClosed k Z.unop
  map h := restrictClosedMap k h.unop.le
  map_id Z := restrictClosedMap_refl Z.unop
  map_comp _ _ := (restrictClosedMap_comp _ _).symm

/-- The inverse image of `F^Z` is `(f⁻¹ F)^{f⁻¹ Z}`. -/
theorem exists_pullback_restrictClosed_iso (f : X ⟶ Y) (Z : Closeds Y) (F : ModuleSheaf k Y) :
    ∃ e : (pullback k f).obj ((restrictClosed k Z).obj F) ≅
        (restrictClosed k (Z.preimage f.hom.continuous)).obj ((pullback k f).obj F),
      (pullback k f).map ((toRestrictClosed k Z).app F) ≫ e.hom =
        (toRestrictClosed k (Z.preimage f.hom.continuous)).app _ := by
  let W : Closeds X := Z.preimage f.hom.continuous
  have hG : supportedOn k (W : Set X) ((pullback k f).obj ((restrictClosed k Z).obj F)) :=
    supportedOn_pullback f (supportedOn_restrictClosed Z F)
  obtain ⟨ψ, hψ, -⟩ := existsUnique_toRestrictClosed_comp (F := (pullback k f).obj F) hG
    ((pullback k f).map ((toRestrictClosed k Z).app F))
  have h : IsIso ψ := by
    rw [isIso_iff_stalk]
    intro x
    by_cases hx : x ∈ W
    · have h1 := isIso_stalk_toRestrictClosed W ((pullback k f).obj F) hx
      have h2 : IsIso ((stalk k x).map ((toRestrictClosed k W).app ((pullback k f).obj F)) ≫
          (stalk k x).map ψ) := by
        rw [← Functor.map_comp, hψ]
        exact (isIso_stalk_pullback_map_iff f x _).2 (isIso_stalk_toRestrictClosed Z F hx)
      exact IsIso.of_isIso_comp_left
        ((stalk k x).map ((toRestrictClosed k W).app ((pullback k f).obj F))) _
    · exact (supportedOn_restrictClosed W _ x hx).isIso (hG x hx) _
  exact ⟨(asIso ψ).symm, (IsIso.comp_inv_eq ψ).2 hψ.symm⟩

/-! ### The part of a sheaf on the difference of two closed subsets -/

section Diff

variable {Z Z' W W' : Closeds X} (h : Z' ≤ Z) (h' : W' ≤ W) (hW : W ≤ Z) (hW' : W' ≤ Z')

variable (k) in
/-- The part of the sheaf `F` on `Z \ Z'`, extended by zero: the kernel of `F^Z ⟶ F^{Z'}`. -/
noncomputable def restrictDiff : ModuleSheaf k X ⥤ ModuleSheaf k X where
  obj F := kernel ((restrictClosedMap k h).app F)
  map φ := kernel.map _ _ ((restrictClosed k Z).map φ) ((restrictClosed k Z').map φ)
    ((restrictClosedMap k h).naturality φ).symm
  map_id F := by simp
  map_comp {F G H} φ ψ := by simp [← cancel_mono (kernel.ι ((restrictClosedMap k h).app H))]

variable (k) in
/-- The inclusion in `F^Z`. -/
noncomputable def restrictDiffι : restrictDiff k h ⟶ restrictClosed k Z where
  app F := kernel.ι ((restrictClosedMap k h).app F)
  naturality _ _ _ := kernel.lift_ι _ _ _

instance {Z Z' : Closeds (TopCat.of S)} (h : Z' ≤ Z) (F : ModuleSheaf k (TopCat.of S)) :
    Mono ((restrictDiffι k h).app F) :=
  inferInstanceAs (Mono (kernel.ι ((restrictClosedMap k h).app F)))

@[reassoc (attr := simp)]
theorem restrictDiffι_comp_restrictClosedMap (F : ModuleSheaf k X) :
    (restrictDiffι k h).app F ≫ (restrictClosedMap k h).app F = 0 :=
  kernel.condition ((restrictClosedMap k h).app F)

variable (k) in
/-- The sequence `0 → F_{Z \ Z'} → F^Z → F^{Z'} → 0`. -/
noncomputable def restrictDiffSequence (F : ModuleSheaf k X) : ShortComplex (ModuleSheaf k X) :=
  ShortComplex.mk _ _ (restrictDiffι_comp_restrictClosedMap h F)

theorem shortExact_restrictDiffSequence (F : ModuleSheaf k X) :
    (restrictDiffSequence k h F).ShortExact where
  exact := ShortComplex.exact_kernel ((restrictClosedMap k h).app F)
  mono_f := inferInstanceAs (Mono ((restrictDiffι k h).app F))
  epi_g := inferInstanceAs (Epi ((restrictClosedMap k h).app F))

theorem isIso_stalk_restrictDiffι (F : ModuleSheaf k X) {x : X} (hx : x ∉ Z') :
    IsIso ((stalk k x).map ((restrictDiffι k h).app F)) := by
  have h1 := (shortExact_restrictDiffSequence h F).map_of_exact (stalk k x)
  have := h1.mono_f
  have : Epi ((restrictDiffSequence k h F).map (stalk k x)).f := h1.exact.epi_f
    ((supportedOn_restrictClosed Z' F x hx).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((restrictDiffSequence k h F).map (stalk k x)).f

theorem supportedOn_restrictDiff (F : ModuleSheaf k X) :
    supportedOn k ((Z : Set X) \ Z') ((restrictDiff k h).obj F) := by
  intro x hx
  have h1 := (shortExact_restrictDiffSequence h F).map_of_exact (stalk k x)
  have : Mono ((stalk k x).map ((restrictDiffι k h).app F)) := h1.mono_f
  by_cases hZ : x ∈ Z
  · have := isIso_stalk_restrictClosedMap h F fun _ => by_contra fun hZ' => hx ⟨hZ, hZ'⟩
    have h2 : (stalk k x).map ((restrictDiffι k h).app F) = 0 := by
      rw [← cancel_mono ((stalk k x).map ((restrictClosedMap k h).app F)), zero_comp]
      exact ((restrictDiffSequence k h F).map (stalk k x)).zero
    exact IsZero.of_mono_eq_zero _ h2
  · exact (supportedOn_restrictClosed Z F x hZ).of_mono
      ((stalk k x).map ((restrictDiffι k h).app F))

instance {Z Z' : Closeds (TopCat.of S)} (h : Z' ≤ Z) :
    (restrictDiff k h).Additive where
  map_add {F G φ ψ} := by
    rw [← cancel_mono ((restrictDiffι k h).app G), Preadditive.add_comp]
    simp only [(restrictDiffι k h).naturality, Functor.map_add, Preadditive.comp_add]

/-- The part on `Z \ Z'` is an exact functor. -/
theorem shortExact_restrictDiff_map {A : ShortComplex (ModuleSheaf k X)} (hA : A.ShortExact) :
    (A.map (restrictDiff k h)).ShortExact := by
  rw [shortExact_iff_stalk]
  intro x
  by_cases hx : x ∈ (Z : Set X) \ Z'
  · let φ : (A.map (restrictDiff k h)).map (stalk k x) ⟶
        (A.map (restrictClosed k Z)).map (stalk k x) :=
      (stalk k x).mapShortComplex.map (A.mapNatTrans (restrictDiffι k h))
    have h1 : IsIso φ.τ₁ := isIso_stalk_restrictDiffι h A.X₁ hx.2
    have h2 : IsIso φ.τ₂ := isIso_stalk_restrictDiffι h A.X₂ hx.2
    have h3 : IsIso φ.τ₃ := isIso_stalk_restrictDiffι h A.X₃ hx.2
    have := ShortComplex.isIso_of_isIso φ
    refine ShortComplex.shortExact_of_iso (asIso φ).symm ?_
    exact (hA.map_of_exact (restrictClosed k Z)).map_of_exact (stalk k x)
  · have h1 (F : ModuleSheaf k X) := supportedOn_restrictDiff h F x hx
    exact { exact := ShortComplex.exact_of_isZero_X₂ _ (h1 A.X₂)
            mono_f := ⟨fun _ _ _ => (h1 A.X₁).eq_of_tgt _ _⟩
            epi_g := ⟨fun _ _ _ => (h1 A.X₃).eq_of_src _ _⟩ }

private theorem restrictDiff_instances :
    PreservesFiniteLimits (restrictDiff k h) ∧ PreservesFiniteColimits (restrictDiff k h) :=
  ((restrictDiff k h).exact_tfae.out 1 4).1 fun _ => shortExact_restrictDiff_map h

instance {Z Z' : Closeds (TopCat.of S)} (h : Z' ≤ Z) : PreservesFiniteLimits (restrictDiff k h) :=
  (restrictDiff_instances h).1

instance {Z Z' : Closeds (TopCat.of S)} (h : Z' ≤ Z) : PreservesFiniteColimits (restrictDiff k h) :=
  (restrictDiff_instances h).2

variable (k) in
/-- The natural map between the parts on `Z \ Z'` and on `W \ W'`, for `W ⊆ Z` and `W' ⊆ Z'`. -/
noncomputable def restrictDiffMap : restrictDiff k h ⟶ restrictDiff k h' where
  app F := kernel.map _ _ ((restrictClosedMap k hW).app F) ((restrictClosedMap k hW').app F) (by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, restrictClosedMap_comp, restrictClosedMap_comp])
  naturality F G φ := by
    simp [← cancel_mono (kernel.ι ((restrictClosedMap k h').app G)), restrictDiff]

@[reassoc (attr := simp)]
theorem restrictDiffMap_comp_ι : restrictDiffMap k h h' hW hW' ≫ restrictDiffι k h' =
    restrictDiffι k h ≫ restrictClosedMap k hW := by
  ext F : 2
  exact kernel.lift_ι _ _ _

/-- The part of `F` on `Z \ Z'` depends only on this set. -/
theorem isIso_restrictDiffMap (hd : (Z : Set X) \ Z' = (W : Set X) \ W') :
    IsIso (restrictDiffMap k h h' hW hW') := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  rw [isIso_iff_stalk]
  intro x
  by_cases hx : x ∈ (Z : Set X) \ Z'
  · have hx' : x ∈ (W : Set X) \ W' := by rwa [← hd]
    have h1 := isIso_stalk_restrictDiffι h F hx.2
    have h2 := isIso_stalk_restrictDiffι h' F hx'.2
    have h3 := isIso_stalk_restrictClosedMap hW F fun _ => hx'.1
    have h4 : IsIso ((stalk k x).map ((restrictDiffMap k h h' hW hW').app F) ≫
        (stalk k x).map ((restrictDiffι k h').app F)) := by
      have h5 : (stalk k x).map ((restrictDiffMap k h h' hW hW').app F) ≫
          (stalk k x).map ((restrictDiffι k h').app F) =
          (stalk k x).map ((restrictDiffι k h).app F) ≫
            (stalk k x).map ((restrictClosedMap k hW).app F) := by
        rw [← Functor.map_comp, ← Functor.map_comp, ← NatTrans.comp_app, ← NatTrans.comp_app,
          restrictDiffMap_comp_ι]
      rw [h5]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((stalk k x).map ((restrictDiffι k h').app F))
  · exact (supportedOn_restrictDiff h F x hx).isIso
      (supportedOn_restrictDiff h' F x (by rwa [← hd])) _

end Diff

section Linear

variable {k : Type u} [CommRing k] {S : Type u} [TopologicalSpace S]

instance (Z : Closeds (TopCat.of S)) : (restrictClosed k Z).Linear k :=
  inferInstanceAs ((pullback k (closedIncl Z) ⋙ pushforward k (closedIncl Z)).Linear k)

instance {Z Z' : Closeds (TopCat.of S)} (h : Z' ≤ Z) : (restrictDiff k h).Linear k where
  map_smul {F G} φ r := by
    rw [← cancel_mono ((restrictDiffι k h).app G), Linear.smul_comp]
    simp only [(restrictDiffι k h).naturality, Functor.map_smul, Linear.comp_smul]

end Linear

end ModuleSheaf
