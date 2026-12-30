/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalFamilyClass

/-!
# The class of an extension of diagrams

Let `0 ⟶ M' ⟶ E ⟶ M ⟶ 0` be a short exact sequence of diagrams, with the morphisms `i` and `p`, and
let `s` be linear sections of the maps `E I → M I`, which need not commute with the restrictions. If
`f` is the local map of degree `1` from `M` to `M'` with `i f = δ s - s δ`, then the class of `f` in
the derived category is the connecting morphism `M ⟶ M'⟦1⟧` of the sequence, with the sign `+`. The
same holds for complexes of diagrams.

## Main definitions

* `FaceDiagram.LocalFamily.derivedObjectDiagramIso N`: the object of the derived category of the
  family of a diagram `N` is `N` in degree zero.

## Main results

* `FaceDiagram.LocalFamily.homotopyEquivalent_ofDiagram`: the family of a diagram and the family of
  the complex with this diagram in degree zero are homotopy equivalent.
* `FaceDiagram.LocalFamily.homClass_cochainMap`: the class of a morphism of diagrams is the
  morphism.
* `FaceDiagram.LocalFamily.homClass_eq_singleδ`: the class of an extension of diagrams.
* `FaceDiagram.LocalFamily.homClass_eq_triangleOfSESδ`: the class of an extension of complexes of
  diagrams.
-/

open CategoryTheory LinearMap Finset

universe v u

namespace FaceDiagram

variable {ι : Type u} [LinearOrder ι] {S : Set (Finset ι)} [S.OrdConnected] {R : Type u}
  [CommRing R]

namespace LocalFamily

variable {X Y Z : LocalFamily S R} {n : ℤ}

/-! ### Diagrams in degree zero -/

section Single

variable (N : S ⥤ ModuleCat.{u} R)

/-- The diagram `N`, as a complex in degree zero. -/
private noncomputable abbrev singleComplex : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ :=
  (HomologicalComplex.single _ (.up ℤ) 0).obj N

/-- The projection of the complex to its term of degree zero. -/
private noncomputable def fromSingle : (ofComplex (singleComplex N)).Total →ₗ[R]
    (ofDiagram N).Total :=
  cochainMap (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom ∘ₗ complexProj _ 0

/-- The inclusion of the term of degree zero. -/
private noncomputable def toSingle : (ofDiagram N).Total →ₗ[R]
    (ofComplex (singleComplex N)).Total :=
  complexIncl _ 0 ∘ₗ cochainMap (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv

omit [LinearOrder ι] [S.OrdConnected] in
private theorem cochainMap_zero {N N' : S ⥤ ModuleCat.{u} R} : cochainMap (0 : N ⟶ N') = 0 :=
  LinearMap.ext fun _ => rfl

private theorem fromSingle_mem : fromSingle N ∈ closedHom (ofComplex (singleComplex N))
    (ofDiagram N) 0 := by
  refine comp_mem_closedHom (add_zero 0) (cochainMap_mem_closedHom _)
    (mem_closedHom_iff.2 ⟨complexProj_mem 0, LinearMap.ext fun x => ?_⟩)
  have h1 := complexProj_D (neg_add_cancel 1) x
  rw [HomologicalComplex.single_obj_d, cochainMap_zero, Int.negOnePow_zero, Units.val_one,
    one_smul] at h1
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  exact (h1.trans (zero_add _)).symm

private theorem toSingle_mem : toSingle N ∈ closedHom (ofDiagram N)
    (ofComplex (singleComplex N)) 0 := by
  refine comp_mem_closedHom (add_zero 0) ⟨complexIncl_mem 0, ?_⟩ (cochainMap_mem_closedHom _)
  refine (bracket_complexIncl (zero_add 1)).trans ?_
  rw [HomologicalComplex.single_obj_d, cochainMap_zero]
  exact LinearMap.comp_zero _

private theorem fromSingle_toSingle (x) : fromSingle N (toSingle N x) = x := by
  refine (congrArg (cochainMap (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom)
    (complexProj_complexIncl 0 _)).trans (funext fun I => ?_)
  exact congrArg (fun φ : N ⟶ N => φ.app I (x I))
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv_hom_id

private theorem toSingle_fromSingle (x) : toSingle N (fromSingle N x) = x := by
  have h1 : toSingle N (fromSingle N x) = complexIncl _ 0 (complexProj _ 0 x) := by
    refine congrArg (complexIncl _ 0) (funext fun I => ?_)
    exact congrArg (fun φ : (singleComplex N).X 0 ⟶ (singleComplex N).X 0 =>
      φ.app I (complexProj _ 0 x I)) (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom_inv_id
  rw [h1]
  refine funext fun I => funext fun q => ?_
  by_cases hq : q = 0
  · subst hq
    exact complexIncl_complexProj_apply_self 0 x I
  · have h2 : Limits.IsZero (((singleComplex N).X q).obj I) :=
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 N q hq).obj I
    exact (ModuleCat.subsingleton_of_isZero h2).elim _ _

private theorem isHomotopyEquiv_fromSingle : IsHomotopyEquiv (ofComplex (singleComplex N)).D
    (ofDiagram N).D (fromSingle N) (toSingle N) 0 0 where
  comm := by simpa using (mem_closedHom_iff.1 (fromSingle_mem N)).2.symm
  comm' := by simpa using (mem_closedHom_iff.1 (toSingle_mem N)).2.symm
  homotopy := by
    rw [mul_zero, zero_mul, add_zero, sub_eq_zero]
    exact LinearMap.ext fun x => (toSingle_fromSingle N x).symm
  homotopy' := by
    rw [mul_zero, zero_mul, add_zero, sub_eq_zero]
    exact LinearMap.ext fun x => (fromSingle_toSingle N x).symm

/-- The two families of a diagram are homotopy equivalent: as a diagram, and as a complex in degree
zero. -/
theorem homotopyEquivalent_ofDiagram : HomotopyEquivalent (ofDiagram N)
    (ofComplex ((HomologicalComplex.single _ (.up ℤ) 0).obj N)) :=
  .symm ⟨_, (fromSingle_mem N).1, _, (toSingle_mem N).1, 0, Submodule.zero_mem _, 0,
    Submodule.zero_mem _, isHomotopyEquiv_fromSingle N⟩

private theorem fromSingle_naturality {N N' : S ⥤ ModuleCat.{u} R} (φ : N ⟶ N') :
    cochainMap φ ∘ₗ fromSingle N =
      fromSingle N' ∘ₗ (ofHom ((HomologicalComplex.single _ (.up ℤ) 0).map φ)).1 := by
  refine LinearMap.ext fun x => funext fun I => ?_
  have h1 := congrArg (fun ψ : (singleComplex N).X 0 ⟶ N' => ψ.app I (complexProj _ 0 x I))
    ((Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans
      (HomologicalComplex.single_map_f_self (.up ℤ) 0 φ).symm))
  refine h1.trans (congrArg ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 N').hom.app I) ?_)
  exact map_zsmul (((HomologicalComplex.single _ (.up ℤ) 0).map φ).f 0 |>.app I).hom _ _

private theorem toSingle_naturality {N N' : S ⥤ ModuleCat.{u} R} (φ : N ⟶ N') :
    (ofHom ((HomologicalComplex.single _ (.up ℤ) 0).map φ)).1 ∘ₗ toSingle N =
      toSingle N' ∘ₗ cochainMap φ := by
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun (fromSingle_naturality φ) (toSingle N x)
  have h2 := (congrArg (cochainMap φ) (fromSingle_toSingle N x)).symm.trans h1
  exact (toSingle_fromSingle N' _).symm.trans (congrArg (toSingle N') h2.symm)

section

variable [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)]

/-- The isomorphism between the two families of a diagram: as a diagram, and as a complex in degree
zero. -/
private noncomputable def singleIso :
    (ofComplex (singleComplex N)).derivedObject ≅ (ofDiagram N).derivedObject :=
  isoOfHomotopyEquiv (isHomotopyEquiv_fromSingle N) (fromSingle_mem N).1 (toSingle_mem N).1
    (Submodule.zero_mem _) (Submodule.zero_mem _)

/-- **The object of the derived category of the family of a diagram** is the diagram, in degree
zero. -/
noncomputable def derivedObjectDiagramIso [Finite S] :
    (DerivedCategory.singleFunctor _ 0).obj N ≅ (ofDiagram N).derivedObject :=
  derivedObjectIso (singleComplex N) ≪≫ singleIso N

variable {N} {N' : S ⥤ ModuleCat.{u} R}

/-- The class of a local map between diagrams, in terms of the complexes in degree zero. -/
private theorem homClass_toSingle_comp_fromSingle (f : closedHom (ofDiagram N) (ofDiagram N') n) :
    homClass (ofComplex (singleComplex N)) (ofComplex (singleComplex N')) n
      ⟨toSingle N' ∘ₗ f.1 ∘ₗ fromSingle N, comp_mem_closedHom (add_zero n) (toSingle_mem N')
        (comp_mem_closedHom (zero_add n) f.2 (fromSingle_mem N))⟩ =
      (singleIso N).hom ≫ homClass (ofDiagram N) (ofDiagram N') n f ≫ (singleIso N').inv⟦n⟧' := by
  rw [homClass_comp (zero_add n) ⟨toSingle N', toSingle_mem N'⟩
    ⟨f.1 ∘ₗ fromSingle N, comp_mem_closedHom (zero_add n) f.2 (fromSingle_mem N)⟩,
    homClass_comp (add_zero n) f ⟨fromSingle N, fromSingle_mem N⟩]
  have h1 : homClass _ _ 0 ⟨fromSingle N, fromSingle_mem N⟩ =
    ShiftedHom.mk₀ 0 rfl (singleIso N).hom := homClass_zero _
  have h2 : homClass _ _ 0 ⟨toSingle N', toSingle_mem N'⟩ =
    ShiftedHom.mk₀ 0 rfl (singleIso N').inv := homClass_zero _
  rw [h1, h2, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc]

/-- **The class of a morphism** `φ` **of diagrams is** `φ`. -/
theorem homClass_cochainMap [Finite S] (φ : N ⟶ N') :
    homClass (ofDiagram N) (ofDiagram N') 0 ⟨cochainMap φ, cochainMap_mem_closedHom φ⟩ =
      ShiftedHom.mk₀ 0 rfl ((derivedObjectDiagramIso N).inv ≫
        (DerivedCategory.singleFunctor _ 0).map φ ≫ (derivedObjectDiagramIso N').hom) := by
  have h1 := homClass_toSingle_comp_fromSingle ⟨cochainMap φ, cochainMap_mem_closedHom φ⟩
  have h2 : toSingle N' ∘ₗ cochainMap φ ∘ₗ fromSingle N =
      (ofHom ((HomologicalComplex.single _ (.up ℤ) 0).map φ)).1 :=
    LinearMap.ext fun x => (LinearMap.congr_fun (toSingle_naturality φ) (fromSingle N x)).symm.trans
      (congrArg (ofHom ((HomologicalComplex.single _ (.up ℤ) 0).map φ)).1 (toSingle_fromSingle N x))
  replace h1 := ((congrArg (homClass _ _ 0) (Subtype.ext h2)).symm.trans h1).symm.trans
    (homClass_ofHom _)
  rw [← Iso.eq_inv_comp] at h1
  refine ((Iso.comp_inv_eq ((shiftFunctor _ (0 : ℤ)).mapIso (singleIso N'))).1 h1).trans ?_
  refine (congrArg (· ≫ (singleIso N').hom⟦(0 : ℤ)⟧') (ShiftedHom.mk₀_comp 0 rfl _ _)).symm.trans ?_
  refine (ShiftedHom.comp_mk₀ _ 0 rfl _).symm.trans ?_
  rw [ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
  refine congrArg _ ?_
  rw [derivedObjectDiagramIso, derivedObjectDiagramIso, Iso.trans_inv, Iso.trans_hom,
    Category.assoc, Category.assoc, Category.assoc]
  exact (Category.assoc _ _ _).symm

end

end Single

/-! ### The class of an extension -/

section Extension

variable (i : closedHom X Y 0) (p : closedHom Y Z 0) (hip : p.1 ∘ₗ i.1 = 0)

/-- The sequence of the resolutions. -/
noncomputable def resolutionSequence : ShortComplex (CochainComplex (S ⥤ ModuleCat.{u} R) ℤ) where
  X₁ := X.resolution
  X₂ := Y.resolution
  X₃ := Z.resolution
  f := resolutionMap i
  g := resolutionMap p
  zero := by
    rw [resolutionMap_comp]
    ext n L x
    exact Subtype.ext ((congrArg (· ∘ₗ x.1) hip).trans (LinearMap.zero_comp _))

variable {i p} {s : Z.Total →ₗ[R] Y.Total} {r : Y.Total →ₗ[R] X.Total} (hs : s ∈ localHom Z Y 0)
  (hr : r ∈ localHom Y X 0) (hri : r ∘ₗ i.1 = LinearMap.id) (hps : p.1 ∘ₗ s = LinearMap.id)
  (h : i.1 ∘ₗ r + s ∘ₗ p.1 = LinearMap.id)

/-- Local sections and retractions give sections and retractions of the resolutions. -/
noncomputable def resolutionSplitting (n : ℤ) : ((resolutionSequence i p hip).map
    (HomologicalComplex.eval _ _ n)).Splitting where
  r := postHom ⟨r, hr⟩ n n (add_zero n)
  s := postHom ⟨s, hs⟩ n n (add_zero n)
  f_r := by
    ext L x
    exact Subtype.ext (congrArg (· ∘ₗ x.1) hri)
  s_g := by
    ext L x
    exact Subtype.ext (congrArg (· ∘ₗ x.1) hps)
  id := by
    ext L x
    exact Subtype.ext (congrArg (· ∘ₗ x.1) h)

include hs hr hri hps h in
theorem shortExact_resolutionSequence : (resolutionSequence i p hip).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (resolutionSplitting hip hs hr hri hps h n).shortExact

/-- The connecting morphism of the sequence of the resolutions is the class of the local map `f`
with `i f = [D, s]`. -/
private theorem triangleOfSESδ_resolutionSequence [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)]
    (f : closedHom Z X 1) (hf : i.1 ∘ₗ f.1 = bracket Z Y 0 s) :
    DerivedCategory.triangleOfSESδ (shortExact_resolutionSequence hip hs hr hri hps h) =
      homClass Z X 1 f := by
  have hrs : r ∘ₗ s = 0 := LinearMap.ext fun z => by
    have h1 := congrArg r (LinearMap.congr_fun h (s z))
    have h2 := LinearMap.congr_fun hri (r (s z))
    have h3 : p.1 (s z) = z := LinearMap.congr_fun hps z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, h3] at h1 h2
    rw [h2] at h1
    exact left_eq_add.1 h1.symm
  rw [CochainComplex.HomComplex.Cocycle.triangleOfSESδ_eq_derivedClass _
    (resolutionSplitting hip hs hr hri hps h)]
  refine congrArg _ (Subtype.ext ?_)
  ext p' q hpq L x
  subst hpq
  let x' := show localHom (ofDiagram (corep R L)) Z p' from x
  have h1 : r ∘ₗ bracket _ Y p' (s ∘ₗ x'.1) = f.1 ∘ₗ x'.1 := by
    rw [bracket_comp (add_zero p') s x'.1, ← hf, Int.negOnePow_zero, Units.val_one, one_smul]
    exact LinearMap.ext fun y => (map_add r _ _).trans ((congrArg₂ _ (LinearMap.congr_fun hri _)
      (LinearMap.congr_fun hrs _)).trans (add_zero _))
  refine Subtype.ext (Eq.trans ?_ h1)
  exact congrArg (fun φ => r ∘ₗ (show localHom (ofDiagram (corep R L)) Y (p' + 1) from
    φ.app L (⟨s ∘ₗ x'.1, comp_mem_localHom (add_zero p') hs x'.2⟩ :
      localHom (ofDiagram (corep R L)) Y p')).1) (resolution_d (X := Y) rfl)

omit [LinearOrder ι] [S.OrdConnected] in
include hip in
/-- The section `s` determines a retraction `r` with `i r + s p = 1`. -/
private theorem exists_retraction (hi : ∀ x J, i.1 x J = 0 → x J = 0)
    (hi' : ∀ n x, i.1 x ∈ Y.totalGrading n → x ∈ X.totalGrading n)
    (hex : ∀ y, p.1 y = 0 → ∃ x, i.1 x = y) (hs : s ∈ localHom Z Y 0)
    (hps : p.1 ∘ₗ s = LinearMap.id) :
    ∃ r ∈ localHom Y X 0, r ∘ₗ i.1 = LinearMap.id ∧ i.1 ∘ₗ r + s ∘ₗ p.1 = LinearMap.id := by
  have hinj : Function.Injective i.1 := (injective_iff_map_eq_zero i.1).2 fun x hx =>
    funext fun J => hi x J (congrFun hx J)
  have h1 (y) : p.1 (y - s (p.1 y)) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hps (p.1 y)).symm
  choose r hr using fun y => hex _ (h1 y)
  let r' : Y.Total →ₗ[R] X.Total :=
    { toFun := r
      map_add' y y' := hinj (by rw [map_add, hr, hr, hr, map_add, map_add]; abel)
      map_smul' c y := hinj (by rw [map_smul, hr, hr, map_smul, map_smul, smul_sub]; rfl) }
  have hr' (y) : i.1 (r' y) = y - s (p.1 y) := hr y
  have hsp : s ∘ₗ p.1 ∈ localHom Y Y 0 := comp_mem_localHom (add_zero 0) hs p.2.1
  have h2 : LinearMap.id - s ∘ₗ p.1 ∈ localHom Y Y 0 :=
    Submodule.sub_mem _ id_mem_closedHom.1 hsp
  refine ⟨r', ⟨fun y J hy => hi _ J ?_, fun n y hy => hi' _ _ ?_⟩, ?_, ?_⟩
  · rw [hr']
    exact h2.1 y J hy
  · rw [hr']
    exact h2.2 n y hy
  · refine LinearMap.ext fun x => hinj ?_
    refine (hr' (i.1 x)).trans ?_
    rw [show p.1 (i.1 x) = 0 from LinearMap.congr_fun hip x, map_zero, sub_zero]
    rfl
  · exact LinearMap.ext fun y => by
      rw [LinearMap.add_apply, LinearMap.comp_apply, hr']
      exact sub_add_cancel _ _

end Extension

section ShortExact

variable [Finite S] [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)]

/-- **The class of an extension of complexes.** Let `0 ⟶ M' ⟶ E ⟶ M ⟶ 0` be a short exact sequence
of complexes of diagrams, with the morphisms `i` and `p`, and let `s` be a local section of `p`, of
degree `0`; it need not commute with the differentials. If `f` is the local map from `M` to `M'`
with `i f = D s - s D`, then the class of `f` is the connecting morphism `M ⟶ M'⟦1⟧` of the
sequence, with the sign `+`. -/
theorem homClass_eq_triangleOfSESδ {T : ShortComplex (CochainComplex (S ⥤ ModuleCat.{u} R) ℤ)}
    (hT : T.ShortExact) {s : (ofComplex T.X₃).Total →ₗ[R] (ofComplex T.X₂).Total}
    (hs : s ∈ localHom _ _ 0) (hps : (ofHom T.g).1 ∘ₗ s = LinearMap.id)
    (f : closedHom (ofComplex T.X₃) (ofComplex T.X₁) 1)
    (hf : (ofHom T.f).1 ∘ₗ f.1 = bracket _ _ 0 s) :
    (derivedObjectIso T.X₃).hom ≫ homClass _ _ 1 f =
      DerivedCategory.triangleOfSESδ hT ≫ (derivedObjectIso T.X₁).hom⟦(1 : ℤ)⟧' := by
  have h (q : ℤ) (J : S) : (T.map (HomologicalComplex.eval _ _ q ⋙
      (evaluation S (ModuleCat.{u} R)).obj J)).ShortExact := hT.map_of_exact _
  have h0 : (ofHom T.g).1 ∘ₗ (ofHom T.f).1 = 0 := LinearMap.ext fun x => funext fun J =>
    funext fun q => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (T.map (HomologicalComplex.eval _ _ q ⋙ (evaluation S (ModuleCat.{u} R)).obj J)).zero) (x J q)
  have h1 (q : ℤ) (J : S) (x : (T.X₁.X q).obj J) (hx : (T.f.f q).app J x = 0) : x = 0 :=
    (h q J).moduleCat_injective_f (hx.trans (map_zero _).symm)
  obtain ⟨r, hr, hri, hrs⟩ := exists_retraction h0
    (fun x J hx => funext fun q => h1 q J _ (congrFun hx q))
    (fun n x hx => mem_piGrading_iff.2 fun J => mem_prodGrading_iff.2 fun q hq => h1 q J _
      (mem_prodGrading_iff.1 (mem_piGrading_iff.1 hx J) q hq))
    (fun y hy => by
      choose x hx using fun J q => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (h q J).exact (y J q)).1 (congrFun (congrFun hy J) q)
      exact ⟨x, funext fun J => funext fun q => hx J q⟩) hs hps
  rw [← triangleOfSESδ_resolutionSequence h0 hs hr hri hps hrs f hf]
  let φ : T ⟶ resolutionSequence (ofHom T.f) (ofHom T.g) h0 :=
    { τ₁ := resolutionι T.X₁, τ₂ := resolutionι T.X₂, τ₃ := resolutionι T.X₃,
      comm₁₂ := resolutionι_naturality T.f, comm₂₃ := resolutionι_naturality T.g }
  exact (DerivedCategory.triangleOfSESδ_naturality hT _ φ).symm

omit [LinearOrder ι] [S.OrdConnected] [Finite S] [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)] in
private theorem bracket_comp_comp {W : LocalFamily S R} {g : Z.Total →ₗ[R] W.Total}
    {f : X.Total →ₗ[R] Y.Total} (hg : g ∈ closedHom Z W 0) (hf : f ∈ closedHom X Y 0)
    (s : Y.Total →ₗ[R] Z.Total) :
    bracket X W n (g ∘ₗ s ∘ₗ f) = g ∘ₗ bracket Y Z n s ∘ₗ f := by
  rw [bracket_comp (add_zero n) g, bracket_comp (zero_add n) s, show bracket Z W 0 g = 0 from hg.2,
    show bracket X Y 0 f = 0 from hf.2, LinearMap.zero_comp, LinearMap.comp_zero, smul_zero,
    add_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

/-- **The class of an extension of diagrams.** Let `0 ⟶ M' ⟶ E ⟶ M ⟶ 0` be a short exact sequence of
diagrams, with the morphisms `i` and `p`, and let `s` be linear sections of the maps `E I → M I`. If
`f` is the local map from `M` to `M'` with `i f = δ s - s δ`, then the class of `f` is the
connecting morphism `M ⟶ M'⟦1⟧` of the sequence, with the sign `+`. -/
theorem homClass_eq_singleδ {T : ShortComplex (S ⥤ ModuleCat.{u} R)} (hT : T.ShortExact)
    {s : (ofDiagram T.X₃).Total →ₗ[R] (ofDiagram T.X₂).Total} (hs : s ∈ localHom _ _ 0)
    (hps : cochainMap T.g ∘ₗ s = LinearMap.id) (f : closedHom (ofDiagram T.X₃) (ofDiagram T.X₁) 1)
    (hf : cochainMap T.f ∘ₗ f.1 = bracket _ _ 0 s) :
    (derivedObjectDiagramIso T.X₃).hom ≫ homClass _ _ 1 f =
      hT.singleδ ≫ (derivedObjectDiagramIso T.X₁).hom⟦(1 : ℤ)⟧' := by
  let s' := toSingle T.X₂ ∘ₗ s ∘ₗ fromSingle T.X₃
  have hs' : s' ∈ localHom _ _ 0 := comp_mem_localHom (add_zero 0) (toSingle_mem _).1
    (comp_mem_localHom (add_zero 0) hs (fromSingle_mem _).1)
  have hps' : (ofHom ((HomologicalComplex.single _ (.up ℤ) 0).map T.g)).1 ∘ₗ s' = LinearMap.id :=
    LinearMap.ext fun x =>
      (LinearMap.congr_fun (toSingle_naturality T.g) (s (fromSingle T.X₃ x))).trans
        ((congrArg (toSingle T.X₃) (LinearMap.congr_fun hps (fromSingle T.X₃ x))).trans
          (toSingle_fromSingle T.X₃ x))
  let f' : closedHom (ofComplex (singleComplex T.X₃)) (ofComplex (singleComplex T.X₁)) 1 :=
    ⟨toSingle T.X₁ ∘ₗ f.1 ∘ₗ fromSingle T.X₃, comp_mem_closedHom (add_zero 1) (toSingle_mem _)
      (comp_mem_closedHom (zero_add 1) f.2 (fromSingle_mem _))⟩
  have hf' : (ofHom ((HomologicalComplex.single _ (.up ℤ) 0).map T.f)).1 ∘ₗ f'.1 =
      bracket _ _ 0 s' := by
    refine Eq.trans ?_ (bracket_comp_comp (toSingle_mem T.X₂) (fromSingle_mem T.X₃) s).symm
    refine LinearMap.ext fun x =>
      (LinearMap.congr_fun (toSingle_naturality T.f) (f.1 (fromSingle T.X₃ x))).trans ?_
    exact congrArg (toSingle T.X₂) (LinearMap.congr_fun hf (fromSingle T.X₃ x))
  have h1 : (derivedObjectIso (singleComplex T.X₃)).hom ≫ homClass _ _ 1 f' =
      hT.singleδ ≫ (derivedObjectIso (singleComplex T.X₁)).hom⟦(1 : ℤ)⟧' :=
    homClass_eq_triangleOfSESδ (T := T.map (HomologicalComplex.single _ (.up ℤ) 0))
      (hT.map_of_exact _) hs' hps' f' hf'
  have h2 := (congrArg ((derivedObjectIso (singleComplex T.X₃)).hom ≫ ·)
    (homClass_toSingle_comp_fromSingle f)).symm.trans h1
  rw [derivedObjectDiagramIso, derivedObjectDiagramIso, Iso.trans_hom, Iso.trans_hom,
    Functor.map_comp]
  refine Eq.trans ?_ ((congrArg (· ≫ (singleIso T.X₁).hom⟦(1 : ℤ)⟧') h2).trans
    (Category.assoc _ _ _))
  simp [← Functor.map_comp]

end ShortExact

end LocalFamily

end FaceDiagram
