/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicCover
import Geomlib.Sheaves.ConicSheaf

/-!
# Complexes of sheaves that are conic for a covering

Let `X` be covered by cones `A_I`, for `I` in a finite partially ordered set `N`, as in
`ConicCover N X`; for example `N` is the nerve of a finite family of sets. Let `p_I` be the vertex
of `A_I`. We show that the bounded complexes of sheaves `F` of `k`-modules on `X` whose homology
sheaves are conic for all `A_I` can be replaced by complexes `M` of diagrams `N ⥤ ModuleCat k` such
that `M(I)` is isomorphic to the stalk of `F` at `p_I`: the morphisms `F ⟶ F'⟦n⟧` in the derived
category are the morphisms `M ⟶ M'⟦n⟧`, for all `n`. Here `k` is a commutative ring, and there is no
condition on the space `X` or on the modules.

The proof uses the roof of `Geomlib.Sheaves.NerveComparison`,
```
  D(ModuleSheaf k X) --- 𝒮 ---> D(N ⥤ ModuleSheaf k X) <--- const --- D(N ⥤ ModuleCat k)
```
with `(𝒮 F)(J) = F^{A_J}`. A model of `F` is an object `M` on the right with a morphism
`ε : const M ⟶ 𝒮 F` that is an isomorphism on the stalks at the vertices.

## Main definitions

* `ConicCover.homEquiv`: the bijection for two complexes with given models.
* `ConicCover.SheafModel G`: a model of a single sheaf, a diagram of modules. It gives a model of
  the complex with the sheaf `G` in one degree, see `ConicCover.SheafModel.toModel`.
* `ConicCover.SheafModel.ofIsConic`, `ConicCover.SheafModel.ofConst`: the model of a conic sheaf
  given by global sections, and the constant diagram as a model of a constant sheaf.

## Main results

* `ConicCover.exists_diagrams`: the statement above for a family of complexes `F i`, without the
  category in the middle.
* `ConicCover.isIso_iff_stalk`: a morphism of conic complexes is an isomorphism if and only if it is
  one on the stalks at the vertices.
* `ConicCover.homEquiv_comp`, `ConicCover.homEquiv_id`, `ConicCover.homEquiv_stalk`: the bijections
  are compatible with the composition, and with the maps on the stalks at the vertices.
* `ConicCover.endEquiv`: for one complex the bijections form an isomorphism of algebras.
* `ConicCover.nonempty_model`, `ConicCover.existsUnique_model_iso`: every conic complex has a model,
  and two models are isomorphic by exactly one isomorphism that is compatible with `ε`.
* `ConicCover.Model.exists_cochainComplex`: the model is given by a bounded complex of diagrams.
* `ConicCover.ext_stratum_eq_zero`: the vanishing of extensions that is used in the proof.
-/

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian DerivedCategory
  TopologicalCone ModuleSheaf CategoryTheory

universe w₁ w₂ w₃ w₄ v u

/-! ### Squares of shifted morphisms -/

namespace CategoryTheory.ShiftedHom

variable {A B : Type*} [Category* A] [HasShift A ℤ] [Category* B] [HasShift B ℤ]
  {X X' Y Y' Z Z' : A} {n : ℤ}

/-- An exact functor maps commutative squares of shifted morphisms to such squares. -/
private theorem square_map (G : A ⥤ B) [G.CommShift ℤ] {x : ShiftedHom X X' n}
    {y : ShiftedHom Y Y' n} {u : X ⟶ Y} {u' : X' ⟶ Y'} (h : x ≫ u'⟦n⟧' = u ≫ y) :
    x.map G ≫ (G.map u')⟦n⟧' = G.map u ≫ y.map G := by
  rw [← comp_mk₀ _ 0 rfl, ← mk₀_comp 0 rfl] at h ⊢
  rw [← map_mk₀, ← map_mk₀, ← map_comp, ← map_comp, h]

private theorem square_comp {x : ShiftedHom X X' n} {y : ShiftedHom Y Y' n} {z : ShiftedHom Z Z' n}
    {u : X ⟶ Y} {u' : X' ⟶ Y'} {v : Y ⟶ Z} {v' : Y' ⟶ Z'} (h : x ≫ u'⟦n⟧' = u ≫ y)
    (h' : y ≫ v'⟦n⟧' = v ≫ z) : x ≫ (u' ≫ v')⟦n⟧' = (u ≫ v) ≫ z := by
  rw [Functor.map_comp, reassoc_of% h, h', Category.assoc]

private theorem square_inv {x : ShiftedHom X X' n} {y : ShiftedHom Y Y' n} (u : X ≅ Y)
    (u' : X' ≅ Y') (h : x ≫ u'.hom⟦n⟧' = u.hom ≫ y) : y ≫ u'.inv⟦n⟧' = u.inv ≫ x := by
  rw [Iso.eq_inv_comp, ← reassoc_of% h, ← Functor.map_comp, u'.hom_inv_id, Functor.map_id,
    Category.comp_id]

private theorem square_app {F G : A ⥤ B} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G)
    [NatTrans.CommShift τ ℤ] (x : ShiftedHom X X' n) :
    x.map F ≫ (τ.app X')⟦n⟧' = τ.app X ≫ x.map G := by
  rw [← comp_mk₀ _ 0 rfl, ← mk₀_comp 0 rfl]
  exact map_naturality x τ

end CategoryTheory.ShiftedHom

namespace ConicCover

variable {N : Type v} [PartialOrder N] {X : TopCat.{u}} {C : ConicCover N X} {k : Type u} [Ring k]

/-! ### Extensions between conic sheaves -/

section Sheaves

/-- Let `D` be a sheaf that is conic for `A_I` and zero at the vertex, and let `G` be conic for
`A_I`. Then there are no extensions of `D` by the part of `G` on `A_I \ ∂A_I`. -/
theorem ext_stratum_eq_zero {I : N} {D G : ModuleSheaf k X} (hD : (C.cone I).isConic k D)
    (hD' : IsZero ((ModuleSheaf.stalk k (C.cone I).vertex).obj D)) (hG : (C.cone I).isConic k G)
    (m : ℕ) (a : Ext.{u} D ((C.stratum k I).obj G) m) : a = 0 := by
  let A := (C.cone I).carrier
  let E := (C.stratum k I).obj G
  have hE : ModuleSheaf.supportedOn k ((A : Set X) \ C.boundary I) E :=
    ModuleSheaf.supportedOn_restrictDiff _ G
  let π := (ModuleSheaf.toRestrictClosed k A).app D
  -- the kernel of `D ⟶ D^A` is zero on `A`
  have h1 : ModuleSheaf.supportedOn k (A : Set X)ᶜ (kernel π) :=
    ModuleSheaf.supportedOn_kernel π fun x hx => @IsIso.mono_of_iso _ _ _ _ _
      (ModuleSheaf.isIso_stalk_toRestrictClosed A D (not_not.1 hx))
  have hS : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
    { exact := ShortComplex.exact_kernel π
      mono_f := inferInstance
      epi_g := inferInstanceAs (Epi π) }
  obtain ⟨b, rfl⟩ := Ext.contravariant_sequence_exact₂ hS E a
    (ext_eq_zero_of_supportedOn A.isClosed h1
      (ModuleSheaf.supportedOn_mono Set.sdiff_subset _ hE) _)
  suffices b = 0 by rw [this, Ext.comp_zero]
  -- the map from the part on `A \ ∂A` to the part on `A \ L`
  have hL : C.wall I ≤ C.boundary I := fun x hx => (C.mem_base_or_mem_wall_iff I x).1 (.inr hx)
  have hL' : C.wall I ≤ A := hL.trans (C.boundary_le I)
  have hC : (C.cone I).conicOnRays k ((ModuleSheaf.restrictClosed k A).obj D) := by
    refine conicOnRays_iff.2 ⟨conicOn_restrictClosed hD, hD'.of_iso ?_⟩
    have := ModuleSheaf.isIso_stalk_toRestrictClosed A D (C.cone I).vertex_mem
    exact (asIso ((ModuleSheaf.stalk k (C.cone I).vertex).map π)).symm
  refine TopologicalCone.ext_eq_zero_of_supportedOn_compl_base hC
    (TopologicalCone.conicOn_restrictDiff hG hL' (C.isUnionOfRays_wall I))
    (fun x hx => hE x fun h => h.2 ((C.mem_base_or_mem_wall_iff I x).1 (.inl (not_not.1 hx))))
    ((ModuleSheaf.restrictDiffMap k (C.boundary_le I) hL' le_rfl hL).app G) (fun x hx => ?_) b
  by_cases h : x ∈ (A : Set X) \ C.boundary I
  · have h2 := isIso_stalk_restrictDiffι (C.boundary_le I) G h.2
    have h3 := isIso_stalk_restrictDiffι hL' G fun h' => h.2 (hL h')
    have h4 := isIso_stalk_restrictClosedMap (le_refl A) G fun _ => h.1
    have h5 := congrArg ((stalk k x).map) (NatTrans.congr_app
      (restrictDiffMap_comp_ι (k := k) (C.boundary_le I) hL' le_rfl hL) G)
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Functor.map_comp] at h5
    have h6 : IsIso ((stalk k x).map ((restrictDiffMap k (C.boundary_le I) hL' le_rfl hL).app G) ≫
        (stalk k x).map ((restrictDiffι k hL').app G)) := by
      rw [h5]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((stalk k x).map ((restrictDiffι k hL').app G))
  · refine (hE x h).isIso (ModuleSheaf.supportedOn_restrictDiff hL' G x fun h' => h ⟨h'.1, ?_⟩) _
    exact fun hx' => ((C.mem_base_or_mem_wall_iff I x).2 hx').elim hx h'.2

end Sheaves

/-! ### The two bijections for models -/

section Models

variable [HasDerivedCategory.{w₁} (ModuleSheaf k X)] [HasDerivedCategory.{w₂} (N ⥤ ModuleSheaf k X)]
  {F F' F'' : DerivedCategory (ModuleSheaf k X)}

/-- The homology sheaves of the restriction of a conic complex to `A_J`. -/
private theorem conicOn_homology_restriction (hF : C.isConicComplex k F) (J : N) (n : ℤ) :
    (C.cone J).conicOn k ((homologyFunctor _ n).obj ((derivedEvaluation (ModuleSheaf k X) J).obj
      ((C.restriction k).mapDerivedCategory.obj F))) := by
  let e := (Functor.mapDerivedCategoryHomologyIso ((evaluation N (ModuleSheaf k X)).obj J) n).app
      ((C.restriction k).mapDerivedCategory.obj F) ≪≫
    ((evaluation N (ModuleSheaf k X)).obj J).mapIso
      (((C.restriction k).mapDerivedCategoryHomologyIso n).app F)
  exact ObjectProperty.prop_of_iso _ e.symm (conicOn_restrictClosed (hF.2 n J))

variable [HasDerivedCategory.{w₃} (ModuleCat.{u} k)] [HasDerivedCategory.{w₄} (N ⥤ ModuleCat.{u} k)]

/-- If `F` is bounded, then the diagram of a model of `F` is bounded. -/
theorem Model.bounded [Finite N] (M : C.Model F) (hF : TStructure.t.bounded F) :
    TStructure.t.bounded M.diagram :=
  bounded_of_derivedEvaluation fun J => TStructure.t.bounded.prop_of_iso (M.stalkIso J).symm
    (bounded_mapDerivedCategory_obj _ hF)

/-- The model of a bounded complex is given by a bounded complex of diagrams. -/
theorem Model.exists_cochainComplex [Finite N] (M : C.Model F) (hF : TStructure.t.bounded F) :
    ∃ (K : CochainComplex (N ⥤ ModuleCat.{u} k) ℤ) (a b : ℤ),
      K.IsStrictlyGE a ∧ K.IsStrictlyLE b ∧ Nonempty (M.diagram ≅ Q.obj K) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := M.bounded hF
  obtain ⟨K, h, h', e⟩ := exists_iso_Q_obj_of_isGE_of_isLE M.diagram a b
  exact ⟨K, a, b, h, h', e⟩

/-- The condition in the first variable at `J`. By the choice of the vertex the map from the
constant sheaf `M(J)` to `F^{A_J}` is a bijection on the morphisms from the constant sheaves. -/
private theorem bijectiveOnSources_derivedValueMap (hF : C.isConicComplex k F) (M : C.Model F)
    (J : N) (W : ModuleCat.{u} k) :
    (const k X).mapDerivedCategory.bijectiveOnSources (derivedValueMap M.hom J)
      ((singleFunctor (ModuleCat.{u} k) 0).obj W) := by
  have := M.isIso_stalk J
  refine Functor.bijectiveOnSources_of_retraction (derivedConstStalkIso (C.cone J).vertex) _ ?_
  have hY := bounded_mapDerivedCategory_obj ((evaluation N (ModuleSheaf k X)).obj J)
    (bounded_mapDerivedCategory_obj (C.restriction k) hF.1)
  have h1 := Functor.bijectiveOnTargets_singleFunctor (stalk k (C.cone J).vertex) hY fun j m =>
    bijective_ext_const_stalk (conicOn_homology_restriction hF J j) W m
  rw [Functor.bijectiveOnTargets_id_iff, ← Functor.bijectiveOnSources_id_iff] at h1 ⊢
  exact ObjectProperty.prop_of_iso _ (((const k X).mapDerivedCategorySingleFunctor 0).app W).symm h1

/-- The condition in the second variable at `I`. The kernel and the cokernel of the map from the
constant sheaf `M(I)` to `F^{A_I}`, on the homology sheaves, are zero at the vertex. So they have no
extensions by the part of `F'` on `A_I \ ∂A_I`. -/
private theorem bijectiveOnHomsTo_derivedValueMap (hF : C.isConicComplex k F)
    (hF' : C.isConicComplex k F') (M : C.Model F) (I : N) :
    bijectiveOnHomsTo ((C.stratum k I).mapDerivedCategory.obj F') (derivedValueMap M.hom I) := by
  let p := (C.cone I).vertex
  let f := derivedValueMap M.hom I
  have h1 (i : ℤ) : IsIso ((stalk k p).map ((homologyFunctor _ i).map f)) :=
    ((stalk k p).isIso_mapDerivedCategory_map_iff f).1 (M.isIso_stalk I) i
  -- the homology sheaves of the source and of the target are conic for `A_I`
  have h2 (i : ℤ) : (C.cone I).isConic k ((homologyFunctor _ i).obj
      ((const k X).mapDerivedCategory.obj ((derivedEvaluation _ I).obj M.diagram))) :=
    ObjectProperty.prop_of_iso _ (((const k X).mapDerivedCategoryHomologyIso i).app _).symm
      ((C.cone I).isConic_const _)
  have h3 (i : ℤ) := (conicOn_homology_restriction hF I i).1
  have h4 (j : ℤ) (D : ModuleSheaf k X) (hD : (C.cone I).isConic k D)
      (hD' : IsZero ((stalk k p).obj D)) (m : ℕ)
      (a : Ext.{u} D ((homologyFunctor _ j).obj ((C.stratum k I).mapDerivedCategory.obj F')) m) :
      a = 0 := by
    let e := ((C.stratum k I).mapDerivedCategoryHomologyIso j).app F'
    rw [← AddEquiv.map_eq_zero_iff (Ext.congrIso (Iso.refl D) e)]
    exact ext_stratum_eq_zero hD hD' (hF'.2 j I) m _
  refine bijectiveOnHomsTo_of_homology f ?_ ?_ (bounded_mapDerivedCategory_obj _ hF'.1)
    (fun i j => h4 j _ (isConic_kernel (h2 i) (h3 i) _) ?_)
    (fun i j => h4 j _ (isConic_cokernel (h2 i) (h3 i) _) ?_)
  · exact bounded_mapDerivedCategory_obj _ (TStructure.t.bounded.prop_of_iso (M.stalkIso I).symm
      (bounded_mapDerivedCategory_obj _ hF.1))
  · exact bounded_mapDerivedCategory_obj _ (bounded_mapDerivedCategory_obj _ hF.1)
  · refine supportedOn_kernel (S := {p}ᶜ) _ (fun x hx => ?_) p (fun h => h rfl)
    obtain rfl : x = p := not_not.1 hx
    have := h1 i
    infer_instance
  · refine supportedOn_cokernel (S := {p}ᶜ) _ (fun x hx => ?_) p (fun h => h rfl)
    obtain rfl : x = p := not_not.1 hx
    have := h1 i
    infer_instance

/-- **The comparison in the second variable.** For conic complexes `F` and `F'` and a model `(M, ε)`
of `F` the map `Hom (F, F'⟦n⟧) → Hom (const M, (𝒮 F')⟦n⟧)`, `α ↦ 𝒮(α) ∘ ε`, is bijective. -/
theorem bijectiveOnTargets_restriction [Finite N] (hF : C.isConicComplex k F)
    (hF' : C.isConicComplex k F') (M : C.Model F) :
    (C.restriction k).mapDerivedCategory.bijectiveOnTargets M.hom F' := by
  refine C.prop_of_stratum k _ fun I => ?_
  let K := Q.objPreimage F'
  let e : Q.obj (((C.stratum k I).mapHomologicalComplex (.up ℤ)).obj K) ≅
      (C.stratum k I).mapDerivedCategory.obj F' :=
    ((C.stratum k I).mapDerivedCategoryFactors.app K).symm ≪≫
      (C.stratum k I).mapDerivedCategory.mapIso (Q.objObjPreimageIso F')
  refine bijectiveOnTargets_of_isCoinducedFrom (C.toRestriction k) M.hom (I := I) e
    (fun i => C.isCoinducedFrom_stratum k I (K.X i)) ?_ ?_
  · refine C.bijectiveOnHomsTo_derivedConstToValue_app hF.1
      (bounded_mapDerivedCategory_obj _ hF'.1) fun j => ?_
    exact ObjectProperty.prop_of_iso _
      (((C.stratum k I).mapDerivedCategoryHomologyIso j).app F').symm
      (supportedOn_mono Set.sdiff_subset _ (supportedOn_restrictDiff (C.boundary_le I) _))
  · let W := bijectiveOnHomsTo ((C.stratum k I).mapDerivedCategory.obj F')
    exact MorphismProperty.of_precomp W (W' := W)
      ((derivedEvaluationOnDiagrams (const k X) I).hom.app M.diagram) _
      (bijectiveOnHomsTo_of_isIso _ _) (bijectiveOnHomsTo_derivedValueMap hF hF' M I)

/-- **The comparison in the first variable.** For a bounded complex `F`, a conic complex `F'` and
models `(M, ε)` and `(M', ε')` of them the map `Hom (M, M'⟦n⟧) → Hom (const M, (𝒮 F')⟦n⟧)`,
`β ↦ ε'⟦n⟧ ∘ const β`, is bijective. -/
theorem bijectiveOnSources_const [Finite N] (hF : TStructure.t.bounded F)
    (hF' : C.isConicComplex k F') (M : C.Model F) (M' : C.Model F') :
    ((const k X).onDiagrams N).mapDerivedCategory.bijectiveOnSources M'.hom M.diagram :=
  bijectiveOnSources_onDiagrams_of_bounded (M.bounded hF) _
    (bijectiveOnSources_derivedValueMap hF' M')

end Models

/-! ### The comparison -/

section Comparison

variable {k : Type u} [CommRing k] [HasDerivedCategory.{w₁} (ModuleSheaf k X)]
  [HasDerivedCategory.{w₂} (N ⥤ ModuleSheaf k X)] [HasDerivedCategory.{w₃} (ModuleCat.{u} k)]
  [HasDerivedCategory.{w₄} (N ⥤ ModuleCat.{u} k)] [Finite N]
  {F F' F'' : DerivedCategory (ModuleSheaf k X)}

/-- **Complexes of sheaves that are conic for a covering are given by their diagrams.** Let `F` and
`F'` be bounded complexes of sheaves whose homology sheaves are conic for the covering `C`, and let
`(M, ε)` and `(M', ε')` be models of them. Then `Hom (F, F'⟦n⟧) ≅ Hom (M, M'⟦n⟧)` for all `n : ℤ`.
The image `β` of `α` is the only morphism such that `𝒮(α) ∘ ε = ε'⟦n⟧ ∘ c(β)`, see
`ConicCover.homEquiv_eq_iff`. -/
noncomputable def homEquiv (hF : C.isConicComplex k F) (hF' : C.isConicComplex k F')
    (M : C.Model F) (M' : C.Model F') (n : ℤ) :
    ShiftedHom F F' n ≃ₗ[k] ShiftedHom M.diagram M'.diagram n :=
  ShiftedHom.correspondenceEquiv k (bijectiveOnTargets_restriction hF hF' M)
    (bijectiveOnSources_const hF.1 hF' M M') n

variable (hF : C.isConicComplex k F) (hF' : C.isConicComplex k F') (hF'' : C.isConicComplex k F'')
  (M : C.Model F) (M' : C.Model F') (M'' : C.Model F'')

theorem homEquiv_eq_iff {n : ℤ} {α : ShiftedHom F F' n}
    {β : ShiftedHom M.diagram M'.diagram n} : homEquiv hF hF' M M' n α = β ↔
      ShiftedHom.Corresponds (S := (C.restriction k).mapDerivedCategory)
        (T := ((const k X).onDiagrams N).mapDerivedCategory) M.hom M'.hom α β :=
  ShiftedHom.correspondenceEquiv_eq_iff _ _

theorem homEquiv_comp {n m l : ℤ} (α : ShiftedHom F F' n) (β : ShiftedHom F' F'' m)
    (h : m + n = l) : homEquiv hF hF'' M M'' l (α.comp β h) =
      (homEquiv hF hF' M M' n α).comp (homEquiv hF' hF'' M' M'' m β) h :=
  ShiftedHom.correspondenceEquiv_comp _ _ _ _ _ _ α β h

theorem homEquiv_id : homEquiv hF hF M M 0 (.mk₀ 0 rfl (𝟙 F)) = .mk₀ 0 rfl (𝟙 M.diagram) :=
  ShiftedHom.correspondenceEquiv_id _ _

/-- **The bijection is compatible with the stalks.** Let `β : M ⟶ M'⟦n⟧` be the image of
`α : F ⟶ F'⟦n⟧`. Then the value of `β` at `J` is the map of `α` on the stalks at the vertex `p_J`,
under the isomorphisms `M(J) ≅ F_{p_J}` and `M'(J) ≅ F'_{p_J}`. -/
theorem homEquiv_stalk {n : ℤ} (α : ShiftedHom F F' n) (J : N) :
    (homEquiv hF hF' M M' n α).map (derivedEvaluation (ModuleCat.{u} k) J) ≫
        (M'.stalkIso J).hom⟦n⟧' =
      (M.stalkIso J).hom ≫ α.map (stalk k (C.cone J).vertex).mapDerivedCategory := by
  let β := homEquiv hF hF' M M' n α
  have h : ShiftedHom.Corresponds M.hom M'.hom α β := (homEquiv_eq_iff hF hF' M M').1 rfl
  let G := (stalk k (C.cone J).vertex).mapDerivedCategory
  have h1 := ShiftedHom.square_app (derivedConstStalkIso (C.cone J).vertex).hom
    (β.map (derivedEvaluation (ModuleCat.{u} k) J))
  rw [ShiftedHom.id_map, ShiftedHom.comp_map] at h1
  have h2 := ShiftedHom.square_app (derivedEvaluationOnDiagrams (const k X) J).hom β
  rw [ShiftedHom.comp_map, ShiftedHom.comp_map] at h2
  have h3 := ShiftedHom.square_map (derivedEvaluation (ModuleSheaf k X) J) h.symm
  have h4 := ShiftedHom.square_app (derivedConstToValue (C.toRestriction k) J) α
  rw [ShiftedHom.id_map, ShiftedHom.comp_map] at h4
  have h5 (F : DerivedCategory (ModuleSheaf k X)) :=
    C.isIso_stalk_derivedConstToValue_app (C.cone J).vertex_mem F
  exact ShiftedHom.square_comp h1 (ShiftedHom.square_comp
    (ShiftedHom.square_map G (ShiftedHom.square_comp h2 h3))
    (ShiftedHom.square_inv (asIso (G.map ((derivedConstToValue (C.toRestriction k) J).app F)))
      (asIso (G.map ((derivedConstToValue (C.toRestriction k) J).app F')))
      (ShiftedHom.square_map G h4)))

/-- **The algebras of shifted endomorphisms** of a complex and of its model are isomorphic. -/
noncomputable def endEquiv : ShiftedEnd F ≃ₐ[k] ShiftedEnd M.diagram :=
  ShiftedEnd.correspondenceEquiv k (bijectiveOnTargets_restriction hF hF M)
    (bijectiveOnSources_const hF.1 hF M M)

theorem endEquiv_of {n : ℤ} (α : ShiftedHom F F n) :
    endEquiv hF M (.of α) = .of (homEquiv hF hF M M n α) :=
  ShiftedEnd.correspondenceEquiv_of _ _ α

/-- **Uniqueness of the model.** Two models `(M, ε)` and `(M', ε')` of a conic complex are
isomorphic by exactly one isomorphism that is compatible with `ε` and `ε'`. -/
theorem existsUnique_model_iso (hF : C.isConicComplex k F) (M M' : C.Model F) :
    ∃! e : M.diagram ≅ M'.diagram,
      ((const k X).onDiagrams N).mapDerivedCategory.map e.hom ≫ M'.hom = M.hom := by
  let T := ((const k X).onDiagrams N).mapDerivedCategory
  -- there is exactly one morphism compatible with the structure maps
  have key (M M' : C.Model F) : ∃! g : M.diagram ⟶ M'.diagram, T.map g ≫ M'.hom = M.hom := by
    have h (g : M.diagram ⟶ M'.diagram) : T.map g ≫ M'.hom = M.hom ↔
        homEquiv hF hF M M' 0 (.mk₀ 0 rfl (𝟙 F)) = .mk₀ 0 rfl g := by
      rw [homEquiv_eq_iff, ShiftedHom.Corresponds.mk₀_iff, CategoryTheory.Functor.map_id,
        Category.comp_id, eq_comm]
    simp only [h]
    exact (ShiftedHom.homEquiv 0 rfl).bijective.existsUnique _ |>.imp fun g hg =>
      ⟨hg.1.symm, fun g' hg' => hg.2 g' hg'.symm⟩
  obtain ⟨g, hg, hg'⟩ := key M M'
  obtain ⟨g₁, hg₁, -⟩ := key M' M
  have hid (M M' : C.Model F) (g : M.diagram ⟶ M'.diagram) (g₁ : M'.diagram ⟶ M.diagram)
      (hg : T.map g ≫ M'.hom = M.hom) (hg₁ : T.map g₁ ≫ M.hom = M'.hom) : g ≫ g₁ = 𝟙 _ :=
    (key M M).unique (by rw [Functor.map_comp, Category.assoc, hg₁, hg])
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
  exact ⟨⟨g, g₁, hid M M' g g₁ hg hg₁, hid M' M g₁ g hg₁ hg⟩, hg, fun e he => Iso.ext (hg' _ he)⟩

/-! ### Existence of models -/

omit [Finite N] [HasDerivedCategory.{w₁} (ModuleSheaf k X)]
  [HasDerivedCategory.{w₂} (N ⥤ ModuleSheaf k X)] [HasDerivedCategory.{w₃} (ModuleCat.{u} k)]
  [HasDerivedCategory.{w₄} (N ⥤ ModuleCat.{u} k)] in
/-- For a sheaf `F` on a cone `A` that is conic and zero outside `A` the map from the global
sections to the stalk at the vertex is an isomorphism. We state this for the map from the constant
sheaf that is given by the global sections to `F`. -/
theorem isIso_stalk_constAdj_counit_app {A : TopologicalCone X} {F : ModuleSheaf k X}
    (hF : A.conicOn k F) : IsIso ((stalk k A.vertex).map ((constAdj k X).counit.app F)) := by
  let V := ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (op ⊤)).obj F
  let σ := constStalkIso k (X := X) A.vertex
  have h1 (W : ModuleCat.{u} k) : Function.Bijective
      fun φ : (const k X).obj W ⟶ F => (stalk k A.vertex).map φ := by
    have h := (bijective_ext_const_stalk hF W 0).comp (Ext.homEquiv₀ (X := (const k X).obj W)
      (Y := F)).symm.bijective
    refine ((Ext.homEquiv₀ (X := _) (Y := _)).symm.bijective.of_comp_iff' _).1 ?_
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mpr h
    exact (Ext.mapExactFunctor_mk₀ _ φ).symm
  suffices IsIso (σ.inv.app V ≫ (stalk k A.vertex).map ((constAdj k X).counit.app F)) from
    IsIso.of_isIso_comp_left (σ.inv.app V) _
  refine isIso_of_yoneda_map_bijective _ fun W => ?_
  have h2 := ((σ.app W).homFromEquiv (Z := (stalk k A.vertex).obj F)).bijective.comp
    ((h1 W).comp ((constAdj k X).homEquiv W F).symm.bijective)
  refine (congrArg Function.Bijective (funext fun v => ?_)).mpr h2
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (σ.inv.naturality v)).trans ((Category.assoc _ _ _).trans ?_))
  refine congrArg (σ.inv.app W ≫ ·) (((stalk k A.vertex).map_comp ((const k X).map v)
    ((constAdj k X).counit.app F)).symm.trans ?_)
  exact congrArg _ ((constAdj k X).homEquiv_counit W F v).symm

variable (C) in
/-- **A model of a sheaf** `G` for the covering `C`: a diagram `M` of `k`-modules, and a morphism
`ε` from the diagram of the constant sheaves `M(J)` to the diagram of the restrictions `G^{A_J}`
that is an isomorphism on the stalks at the vertices. No derived category occurs here. -/
structure SheafModel (G : ModuleSheaf k X) where
  /-- The diagram `M`. -/
  diagram : N ⥤ ModuleCat.{u} k
  /-- The morphism `ε`. -/
  hom : ((const k X).onDiagrams N).obj diagram ⟶ (C.restriction k).obj G
  isIso_stalk : ∀ J, IsIso ((stalk k (C.cone J).vertex).map (hom.app J))

/-- **The model of a conic sheaf** `G` that consists of the global sections of the sheaves
`G^{A_J}`. -/
noncomputable def SheafModel.ofIsConic {G : ModuleSheaf k X} (hG : C.isConic k G) :
    C.SheafModel G where
  diagram := (C.restriction k).obj G ⋙
    (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (op ⊤)
  hom := Functor.whiskerLeft ((C.restriction k).obj G) (constAdj k X).counit
  isIso_stalk J := isIso_stalk_constAdj_counit_app (conicOn_restrictClosed (hG J))

/-- **The model of a constant sheaf** is the constant diagram. -/
noncomputable def SheafModel.ofConst (V : ModuleCat.{u} k) :
    C.SheafModel ((const k X).obj V) where
  diagram := (Functor.const N).obj V
  hom :=
    { app J := (toRestrictClosed k (C.cone J).carrier).app _
      naturality {I J} h := by
        have h1 := ((C.toRestriction k).app ((const k X).obj V)).naturality h
        refine Eq.trans (congrArg (· ≫ _) ?_) h1
        exact (const k X).map_id V }
  isIso_stalk J := isIso_stalk_toRestrictClosed _ _ (C.cone J).vertex_mem

/-- A diagram that is isomorphic to the diagram of a model is also a model. -/
noncomputable def SheafModel.ofIso {G : ModuleSheaf k X} (M : C.SheafModel G)
    {D : N ⥤ ModuleCat.{u} k} (e : D ≅ M.diagram) : C.SheafModel G where
  diagram := D
  hom := ((const k X).onDiagrams N).map e.hom ≫ M.hom
  isIso_stalk J := by
    have := M.isIso_stalk J
    have h : IsIso (((const k X).onDiagrams N).map e.hom) := inferInstance
    have h1 : IsIso ((((const k X).onDiagrams N).map e.hom).app J) := inferInstance
    rw [NatTrans.comp_app, Functor.map_comp]
    infer_instance

/-- The values of a model of a sheaf are the stalks at the vertices. -/
noncomputable def SheafModel.stalkIso {G : ModuleSheaf k X} (M : C.SheafModel G) (J : N) :
    M.diagram.obj J ≅ (stalk k (C.cone J).vertex).obj G :=
  have := M.isIso_stalk J
  have := isIso_stalk_toRestrictClosed (C.cone J).carrier G (C.cone J).vertex_mem
  ((constStalkIso k (C.cone J).vertex).app (M.diagram.obj J)).symm ≪≫
    asIso ((stalk k (C.cone J).vertex).map (M.hom.app J)) ≪≫
    (asIso ((stalk k (C.cone J).vertex).map
      ((toRestrictClosed k (C.cone J).carrier).app G))).symm

omit [Finite N] in
/-- A model of a sheaf `G` gives a model of the complex that consists of `G` in degree `n`. -/
noncomputable def SheafModel.toModel {G : ModuleSheaf k X} (M : C.SheafModel G) (n : ℤ) :
    C.Model ((singleFunctor (ModuleSheaf k X) n).obj G) where
  diagram := (singleFunctor _ n).obj M.diagram
  hom := ((const k X).onDiagrams N).mapDerivedCategorySingleMap (C.restriction k) M.hom n
  isIso_stalk J := by
    have h := Functor.isIso_map_mapDerivedCategorySingleMap
      (F := (evaluation N (ModuleSheaf k X)).obj J) (stalk k (C.cone J).vertex)
      ((const k X).onDiagrams N) (C.restriction k) M.hom n (M.isIso_stalk J)
    rw [derivedValueMap, Functor.map_comp]
    exact IsIso.comp_isIso' inferInstance h

/-- The middle term of a distinguished triangle has a model if the outer terms are conic complexes
with models. -/
private theorem nonempty_model_of_distTriang
    {T : Pretriangulated.Triangle (DerivedCategory (ModuleSheaf k X))}
    (hT : T ∈ Pretriangulated.distinguishedTriangles) (h₁ : C.isConicComplex k T.obj₁)
    (h₃ : C.isConicComplex k T.obj₃) (M₁ : C.Model T.obj₁) (M₃ : C.Model T.obj₃) :
    Nonempty (C.Model T.obj₂) := by
  let S := (C.restriction k).mapDerivedCategory
  let R := ((const k X).onDiagrams N).mapDerivedCategory
  -- the morphism between the diagrams that corresponds to the boundary map
  let β := homEquiv h₃ h₁ M₃ M₁ 1 T.mor₃
  have hβ : M₃.hom ≫ S.map T.mor₃ ≫ (S.commShiftIso (1 : ℤ)).hom.app T.obj₁ =
      (R.map β ≫ (R.commShiftIso (1 : ℤ)).hom.app M₁.diagram) ≫ M₁.hom⟦(1 : ℤ)⟧' :=
    (homEquiv_eq_iff h₃ h₁ M₃ M₁).1 rfl
  obtain ⟨M, f, g, hM⟩ := Pretriangulated.distinguished_cocone_triangle₂ β
  have hM' := R.map_distinguished _ hM
  have hT' := S.map_distinguished _ hT
  obtain ⟨ε, h1, h2⟩ := Pretriangulated.complete_distinguished_triangle_morphism₂ _ _ hM' hT'
    M₁.hom M₃.hom hβ.symm
  let φ : R.mapTriangle.obj (.mk f g β) ⟶ S.mapTriangle.obj T :=
    { hom₁ := M₁.hom, hom₂ := ε, hom₃ := M₃.hom, comm₁ := h1, comm₂ := h2, comm₃ := hβ.symm }
  refine ⟨⟨M, ε, fun J => ?_⟩⟩
  let E := derivedEvaluation (ModuleSheaf k X) J
  let P := (stalk k (C.cone J).vertex).mapDerivedCategory
  let w := derivedEvaluationOnDiagrams (const k X) J
  -- the condition does not depend on the isomorphisms `w`
  have h3 {M : DerivedCategory (N ⥤ ModuleCat.{u} k)} {Y : DerivedCategory (N ⥤ ModuleSheaf k X)}
      (ε : R.obj M ⟶ Y) : IsIso (P.map (derivedValueMap ε J)) ↔ IsIso (P.map (E.map ε)) := by
    unfold derivedValueMap
    rw [Functor.map_comp]
    exact isIso_comp_left_iff (P.map (w.hom.app M)) _
  refine (h3 ε).2 ?_
  exact Pretriangulated.isIso₂_of_isIso₁₃ (P.mapTriangle.map (E.mapTriangle.map φ))
    (P.map_distinguished _ (E.map_distinguished _ hM'))
    (P.map_distinguished _ (E.map_distinguished _ hT'))
    ((h3 _).1 (M₁.isIso_stalk J)) ((h3 _).1 (M₃.isIso_stalk J))

/-- The complexes that have a model. -/
private def hasModel (C : ConicCover N X) : ObjectProperty (DerivedCategory (ModuleSheaf k X)) :=
  fun F => Nonempty (C.Model F)

omit [Finite N] in
private instance : (hasModel (k := k) C).IsClosedUnderIsomorphisms where
  of_iso {F F'} e hF := by
    obtain ⟨M⟩ := hF
    refine ⟨⟨M.diagram, M.hom ≫ (C.restriction k).mapDerivedCategory.map e.hom, fun J => ?_⟩⟩
    have h1 := M.isIso_stalk J
    have h2 : derivedValueMap (M.hom ≫ (C.restriction k).mapDerivedCategory.map e.hom) J =
        derivedValueMap M.hom J ≫ (derivedEvaluation (ModuleSheaf k X) J).map
          ((C.restriction k).mapDerivedCategory.map e.hom) := by
      simp [derivedValueMap]
    rw [h2, Functor.map_comp]
    infer_instance

/-- **Existence of the model.** Every bounded complex of sheaves whose homology sheaves are conic
for the covering has a model. -/
theorem nonempty_model (hF : C.isConicComplex k F) : Nonempty (C.Model F) :=
  prop_of_bounded_of_homology (C.isConic k) (hasModel C)
    (fun _ hG n => ⟨(SheafModel.ofIsConic hG).toModel n⟩)
    (fun _ hT h₁ h₃ ⟨M₁⟩ ⟨M₃⟩ => nonempty_model_of_distTriang hT h₁ h₃ M₁ M₃) hF.1 hF.2

end Comparison

/-- **Conic complexes as complexes of diagrams.** Let `C` be a covering of `X` by cones, indexed by
a finite partially ordered set `N`, and let `F i` be a family of bounded complexes of sheaves on `X`
whose homology sheaves are conic for `C`. Then there are
* bounded complexes `M i` of diagrams `N ⥤ ModuleCat k`,
* isomorphisms `s i J` from the value of `M i` at `J` to the stalk of `F i` at the vertex `p_J`,
* linear bijections `e i j n : Hom (F i, F j⟦n⟧) ≅ Hom (M i, M j⟦n⟧)` for all `i`, `j` and `n`.

They are compatible with the identities, with the composition and with the maps on the stalks. -/
theorem exists_diagrams [Finite N] {k : Type u} [CommRing k]
    [HasDerivedCategory.{w₁} (ModuleSheaf k X)] [HasDerivedCategory.{w₃} (ModuleCat.{u} k)]
    [HasDerivedCategory.{w₄} (N ⥤ ModuleCat.{u} k)] {ι : Type*}
    (F : ι → DerivedCategory (ModuleSheaf k X)) (hF : ∀ i, C.isConicComplex k (F i)) :
    ∃ (M : ι → DerivedCategory (N ⥤ ModuleCat.{u} k))
      (s : ∀ i J, (derivedEvaluation (ModuleCat.{u} k) J).obj (M i) ≅
        (stalk k (C.cone J).vertex).mapDerivedCategory.obj (F i))
      (e : ∀ i j (n : ℤ), ShiftedHom (F i) (F j) n ≃ₗ[k] ShiftedHom (M i) (M j) n),
      (∀ i, TStructure.t.bounded (M i)) ∧
      (∀ i, e i i 0 (.mk₀ 0 rfl (𝟙 (F i))) = .mk₀ 0 rfl (𝟙 (M i))) ∧
      (∀ i j l (n m p : ℤ) (h : m + n = p) (α : ShiftedHom (F i) (F j) n)
        (β : ShiftedHom (F j) (F l) m),
        e i l p (α.comp β h) = (e i j n α).comp (e j l m β) h) ∧
      ∀ i j n (α : ShiftedHom (F i) (F j) n) J,
        (e i j n α).map (derivedEvaluation (ModuleCat.{u} k) J) ≫ (s j J).hom⟦n⟧' =
          (s i J).hom ≫ α.map (stalk k (C.cone J).vertex).mapDerivedCategory := by
  let := HasDerivedCategory.standard (N ⥤ ModuleSheaf k X)
  let M (i : ι) : C.Model (F i) := (nonempty_model (hF i)).some
  exact ⟨fun i => (M i).diagram, fun i => (M i).stalkIso,
    fun i j n => homEquiv (hF i) (hF j) (M i) (M j) n, fun i => (M i).bounded (hF i).1,
    fun i => homEquiv_id (hF i) (M i),
    fun i j l n m p h α β => homEquiv_comp (hF i) (hF j) (hF l) (M i) (M j) (M l) α β h,
    fun i j n α J => homEquiv_stalk (hF i) (hF j) (M i) (M j) α J⟩

/-- **A morphism of conic complexes is an isomorphism if it is an isomorphism on the stalks at the
vertices.** Here `f : F ⟶ F'` is a morphism of the derived category between bounded complexes whose
homology sheaves are conic for the covering. -/
theorem isIso_iff_stalk [Finite N] {k : Type u} [CommRing k]
    [HasDerivedCategory.{w₁} (ModuleSheaf k X)] [HasDerivedCategory.{w₃} (ModuleCat.{u} k)]
    {F F' : DerivedCategory (ModuleSheaf k X)} (hF : C.isConicComplex k F)
    (hF' : C.isConicComplex k F') (f : F ⟶ F') : IsIso f ↔
      ∀ J, IsIso ((stalk k (C.cone J).vertex).mapDerivedCategory.map f) := by
  refine ⟨fun _ _ => inferInstance, fun h => ?_⟩
  let := HasDerivedCategory.standard (N ⥤ ModuleSheaf k X)
  let := HasDerivedCategory.standard (N ⥤ ModuleCat.{u} k)
  obtain ⟨M⟩ := nonempty_model hF
  obtain ⟨M'⟩ := nonempty_model hF'
  -- the morphism of the models that corresponds to `f`, and its values
  obtain ⟨β, hβ⟩ := (ShiftedHom.homEquiv 0 rfl).surjective
    (homEquiv hF hF' M M' 0 (.mk₀ 0 rfl f))
  have h1 (J : N) : (derivedEvaluation (ModuleCat.{u} k) J).map β ≫ (M'.stalkIso J).hom =
      (M.stalkIso J).hom ≫ (stalk k (C.cone J).vertex).mapDerivedCategory.map f := by
    have h2 := homEquiv_stalk hF hF' M M' (.mk₀ 0 rfl f) J
    rw [← hβ, ← ShiftedHom.comp_mk₀ _ 0 rfl, ← ShiftedHom.mk₀_comp 0 rfl] at h2
    change ((ShiftedHom.mk₀ (0 : ℤ) rfl β).map (derivedEvaluation (ModuleCat.{u} k) J)).comp
      (.mk₀ 0 rfl (M'.stalkIso J).hom) _ = _ at h2
    rw [ShiftedHom.map_mk₀, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
      at h2
    exact (ShiftedHom.homEquiv 0 rfl).injective h2
  have h2 : IsIso β := isIso_of_derivedEvaluation β fun J => by
    have := h J
    rw [(Iso.eq_comp_inv _).2 (h1 J)]
    infer_instance
  -- the inverse
  obtain ⟨g', hg'⟩ := (homEquiv hF' hF M' M 0).surjective (.mk₀ 0 rfl (inv β))
  obtain ⟨g, rfl⟩ := (ShiftedHom.homEquiv 0 rfl).surjective g'
  replace hβ : homEquiv hF hF' M M' 0 (.mk₀ 0 rfl f) = .mk₀ 0 rfl β := hβ.symm
  replace hg' : homEquiv hF' hF M' M 0 (.mk₀ 0 rfl g) = .mk₀ 0 rfl (inv β) := hg'
  refine ⟨g, (ShiftedHom.homEquiv (0 : ℤ) rfl).injective ((homEquiv hF hF M M 0).injective ?_),
    (ShiftedHom.homEquiv (0 : ℤ) rfl).injective ((homEquiv hF' hF' M' M' 0).injective ?_)⟩
  · change homEquiv hF hF M M 0 (.mk₀ 0 rfl (f ≫ g)) = homEquiv hF hF M M 0 (.mk₀ 0 rfl (𝟙 F))
    rw [← ShiftedHom.mk₀_comp_mk₀ f g (add_zero (0 : ℤ)) rfl rfl, homEquiv_comp hF hF' hF M M' M,
      hβ, hg', ShiftedHom.mk₀_comp_mk₀, IsIso.hom_inv_id, homEquiv_id]
  · change homEquiv hF' hF' M' M' 0 (.mk₀ 0 rfl (g ≫ f)) =
      homEquiv hF' hF' M' M' 0 (.mk₀ 0 rfl (𝟙 F'))
    rw [← ShiftedHom.mk₀_comp_mk₀ g f (add_zero (0 : ℤ)) rfl rfl, homEquiv_comp hF' hF hF' M' M M',
      hβ, hg', ShiftedHom.mk₀_comp_mk₀, IsIso.inv_hom_id, homEquiv_id]

end ConicCover
