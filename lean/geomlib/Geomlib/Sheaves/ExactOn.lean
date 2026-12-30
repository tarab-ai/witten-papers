/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.NormalizedSplitting

/-!
# Functors that are exact on one object

Let `C` and `C'` be triangulated categories with t-structures. The restriction of complexes of
sheaves to a submanifold is in general not exact for the perverse t-structures, also not up to a
shift. But it is so on the complexes `F` that are not characteristic for the submanifold. Here we
have the condition for one object `F`: the functor `G` maps the cohomology objects `H^n(F)`, in
degree `n`, to objects in degree `n + r`. This is enough for the theorem of Deligne and for the
normalized splitting.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.IsExactOn t t' G r F`: the condition.

## Main results

* `CategoryTheory.Triangulated.TStructure.isLefschetz_comp_iff`,
  `CategoryTheory.Triangulated.TStructure.isLefschetz_units_smul_iff`: the hypothesis of Deligne's
  theorem for `η`, for the composition of `η` with an automorphism that commutes with `η`, and for
  `a • η`, where `a` is a unit.
* `CategoryTheory.Triangulated.TStructure.IsExactOn.nonempty_coh_iso`: if `F` has a splitting, then
  `H^{n + r}(G(F)) = G(H^n(F))`.
* `CategoryTheory.Triangulated.TStructure.nonempty_coh_obj_iso`: the same for functors that are
  exact on all objects, without a splitting.
* `CategoryTheory.Triangulated.TStructure.IsExactOn.comp`: the composition of two functors.
* `CategoryTheory.Triangulated.TStructure.IsLefschetz.map_of_isExactOn`: the hypothesis of Deligne's
  theorem is preserved.
* `CategoryTheory.Triangulated.TStructure.Splitting.IsNormalized.map_proj_comp_ι`: the normalized
  splitting is mapped to the normalized splitting.
-/

open CategoryTheory Limits Pretriangulated Triangulated

universe v v' v'' u u' u''

namespace CategoryTheory

/-! ### Scalars -/

namespace ShiftedHom

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] {X : C} {m : ℤ} {f : ShiftedHom X X m}
  {μ : X ≅ X}

/-- If the automorphism `μ` commutes with `f`, then it commutes with the powers of `f`. -/
theorem pow_comp_comm (h : μ.hom ≫ f = f ≫ μ.hom⟦m⟧') (k : ℕ) :
    μ.hom ≫ f.pow k = f.pow k ≫ μ.hom⟦(k * m : ℤ)⟧' := by
  induction k with
  | zero =>
    rw [pow, mk₀, Category.id_comp]
    exact (shiftFunctorZero' C _ _).inv.naturality μ.hom
  | succ k ih =>
    rw [pow, comp, ← Category.assoc, ih, Category.assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc]
    congr 2
    exact (shiftFunctorAdd' C m _ _ _).inv.naturality μ.hom

/-- If the automorphism `μ` commutes with `f`, then the powers of `μ ≫ f` and of `f` differ by
automorphisms. -/
theorem exists_pow_comp_eq (h : μ.hom ≫ f = f ≫ μ.hom⟦m⟧') (k : ℕ) :
    ∃ ν : X ≅ X, pow (μ.hom ≫ f : X ⟶ X⟦m⟧) k = ν.hom ≫ f.pow k := by
  induction k with
  | zero => exact ⟨Iso.refl _, (Category.id_comp _).symm⟩
  | succ k ih =>
    obtain ⟨ν, hν⟩ := ih
    refine ⟨ν ≪≫ μ, ?_⟩
    rw [pow, hν, pow, comp, comp, Functor.map_comp, Iso.trans_hom, Category.assoc, Category.assoc,
      Category.assoc]
    rw [← Category.assoc (f.pow k), ← pow_comp_comm h k, Category.assoc]

end ShiftedHom

namespace Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasZeroObject C'] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
  {C'' : Type u''} [Category.{v''} C''] [Preadditive C''] [HasZeroObject C''] [HasShift C'' ℤ]
  [∀ n : ℤ, (shiftFunctor C'' n).Additive] [Pretriangulated C'']
  {t : TStructure C} {t' : TStructure C'} {t'' : TStructure C''} {F F' : C}
  {η : ShiftedHom F F (2 : ℤ)} {c : ℤ}

/-- The hypothesis of Deligne's theorem does not change if `η` is composed with an automorphism of
`F` that commutes with `η`. -/
theorem isLefschetz_comp_iff {μ : F ≅ F} (h : μ.hom ≫ η = η ≫ μ.hom⟦(2 : ℤ)⟧') :
    t.IsLefschetz (μ.hom ≫ η : F ⟶ F⟦(2 : ℤ)⟧) c ↔ t.IsLefschetz η c := by
  refine forall_congr' fun k => ?_
  obtain ⟨ν, hν⟩ := ShiftedHom.exists_pow_comp_eq h k
  rw [hν, Functor.map_comp, isIso_comp_left_iff]

/-- The hypothesis of Deligne's theorem does not change if `η` is multiplied by a unit. -/
theorem isLefschetz_units_smul_iff {K : Type*} [CommRing K] [Linear K C]
    [∀ n : ℤ, (shiftFunctor C n).Linear K] (a : Kˣ) :
    t.IsLefschetz ((a : K) • η) c ↔ t.IsLefschetz η c := by
  let μ : F ≅ F := ⟨(a : K) • 𝟙 F, ((a⁻¹ : Kˣ) : K) • 𝟙 F, by simp [smul_smul],
    by simp [smul_smul]⟩
  have h1 : (a : K) • η = μ.hom ≫ η := by simp [μ]
  have h2 : η ≫ μ.hom⟦(2 : ℤ)⟧' = (a : K) • η := by simp [μ, Functor.map_smul]
  rw [h1]
  exact isLefschetz_comp_iff (h1.symm.trans h2.symm)

/-! ### The condition -/

variable (t t') in
/-- **The functor `G` is exact on `F`, up to a shift by `r`**: it maps the cohomology objects
`H^n(F)`, in degree `n`, to objects in degree `n + r`. Nothing is said on other objects. -/
structure IsExactOn (G : C ⥤ C') (r : ℤ) (F : C) : Prop where
  isLE (n : ℤ) : t'.IsLE (G.obj ((t.coh n).obj F)) (n + r)
  isGE (n : ℤ) : t'.IsGE (G.obj ((t.coh n).obj F)) (n + r)

/-- The summand of degree `n` of a decomposition into objects in one degree is `H^n(F)`. -/
theorem DegreeDecomposition.nonempty_obj_iso [IsTriangulated C] (D : t.DegreeDecomposition F)
    (n : ℤ) : Nonempty (D.obj n ≅ (t.coh n).obj F) := by
  obtain ⟨κ, -⟩ := Splitting.exists_ι_ofMaps D.isLE D.isGE (fun n => D.isIso_coh_map_ι n) n
  exact ⟨κ.symm⟩

namespace IsExactOn

variable {G G₁ : C ⥤ C'} {r : ℤ}

/-- A functor that maps the objects in degree `n` to objects in degree `n + r` is exact on every
object. For `r = 0` this holds for the functors that are exact for the t-structures. -/
theorem of_forall [IsTriangulated C] (hLE : ∀ Y n, t.IsLE Y n → t'.IsLE (G.obj Y) (n + r))
    (hGE : ∀ Y n, t.IsGE Y n → t'.IsGE (G.obj Y) (n + r)) (F : C) : IsExactOn t t' G r F :=
  ⟨fun n => hLE _ n inferInstance, fun n => hGE _ n inferInstance⟩

variable (t) in
/-- The shift by `m` lowers the degree by `m`. -/
theorem shift [IsTriangulated C] (m : ℤ) (F : C) : IsExactOn t t (shiftFunctor C m) (-m) F :=
  .of_forall (fun Y n _ => t.isLE_shift Y n m _) (fun Y n _ => t.isGE_shift Y n m _) F

theorem of_iso (h : IsExactOn t t' G r F) (e : F ≅ F') : IsExactOn t t' G r F' where
  isLE n := have := h.isLE n; t'.isLE_of_iso (G.mapIso ((t.coh n).mapIso e)) _
  isGE n := have := h.isGE n; t'.isGE_of_iso (G.mapIso ((t.coh n).mapIso e)) _

theorem of_natIso (h : IsExactOn t t' G r F) (e : G ≅ G₁) : IsExactOn t t' G₁ r F where
  isLE n := have := h.isLE n; t'.isLE_of_iso (e.app _) _
  isGE n := have := h.isGE n; t'.isGE_of_iso (e.app _) _

variable [IsTriangulated C] [G.Additive]

/-- The image of an object that is bounded and has a splitting is bounded. -/
theorem bounded (h : IsExactOn t t' G r F) (hF : t.bounded F) (s : t.Splitting F) :
    t'.bounded (G.obj F) :=
  ((s.decomposition hF).mapOfObj G r h.isLE h.isGE).bounded

variable [IsTriangulated C']

/-- **The cohomology of the image**: if `F` has a splitting and `G` is exact on `F`, then
`H^{n + r}(G(F)) = G(H^n(F))`. -/
theorem nonempty_coh_iso (h : IsExactOn t t' G r F) (hF : t.bounded F) (s : t.Splitting F) (n : ℤ) :
    Nonempty ((t'.coh (n + r)).obj (G.obj F) ≅ G.obj ((t.coh n).obj F)) := by
  obtain ⟨e⟩ := ((s.decomposition hF).mapOfObj G r h.isLE h.isGE).nonempty_obj_iso (n + r)
  have h1 : G.obj ((t.coh (n + r - r)).obj F) = G.obj ((t.coh n).obj F) := by
    rw [add_sub_cancel_right]
  exact ⟨e.symm ≪≫ eqToIso h1⟩

/-- **Composition**: if `G` is exact on `F` and `H` is exact on `G(F)`, then `G ⋙ H` is exact on
`F`. -/
theorem comp (h : IsExactOn t t' G r F) (hF : t.bounded F) (s : t.Splitting F) {H : C' ⥤ C''}
    {r' : ℤ} (h' : IsExactOn t' t'' H r' (G.obj F)) : IsExactOn t t'' (G ⋙ H) (r + r') F where
  isLE n := by
    obtain ⟨e⟩ := h.nonempty_coh_iso hF s n
    have := h'.isLE (n + r)
    rw [← add_assoc]
    exact t''.isLE_of_iso (H.mapIso e) _
  isGE n := by
    obtain ⟨e⟩ := h.nonempty_coh_iso hF s n
    have := h'.isGE (n + r)
    rw [← add_assoc]
    exact t''.isGE_of_iso (H.mapIso e) _

end IsExactOn

/-- **Exact functors commute with the cohomology.** Let `G` be a functor that maps the objects in
degrees `≤ n` to objects in degrees `≤ n + r`, and similarly for `≥ n`. Then
`H^{n + r}(G(F)) = G(H^n(F))`. Compare
`CategoryTheory.Triangulated.TStructure.IsExactOn.nonempty_coh_iso`, where the condition is only on
the objects `H^n(F)`, and `F` has a splitting. -/
theorem nonempty_coh_obj_iso [IsTriangulated C] [IsTriangulated C'] (G : C ⥤ C') [G.CommShift ℤ]
    [G.IsTriangulated] {r : ℤ}
    (hLE : ∀ Y n, t.IsLE Y n → t'.IsLE (G.obj Y) (n + r))
    (hGE : ∀ Y n, t.IsGE Y n → t'.IsGE (G.obj Y) (n + r)) (F : C) (n : ℤ) :
    Nonempty ((t'.coh (n + r)).obj (G.obj F) ≅ G.obj ((t.coh n).obj F)) := by
  have h1 : IsIso ((t'.coh (n + r)).map (G.map ((t.truncLEι n).app F))) :=
    t'.isIso_coh_map_mor₁ _ (G.map_distinguished _ (t.triangleLEGE_distinguished n (n + 1) rfl F))
      (show n + r < n + 1 + r by lia) (hGE _ _ (inferInstanceAs (t.IsGE ((t.truncGE _).obj F) _)))
  have h2 : IsIso ((t'.coh (n + r)).map (G.map ((t.cohπ n).app F))) :=
    t'.isIso_coh_map_mor₂ _ (G.map_distinguished _
      (t.triangleLEGE_distinguished (n - 1) n (sub_add_cancel n 1) ((t.truncLE n).obj F)))
      (show n - 1 + r < n + r by lia)
      (hLE _ _ (inferInstanceAs (t.IsLE ((t.truncLE _).obj ((t.truncLE n).obj F)) _)))
  have h3 : t'.IsLE (G.obj ((t.coh n).obj F)) (n + r) := hLE _ _ inferInstance
  have h4 : t'.IsGE (G.obj ((t.coh n).obj F)) (n + r) := hGE _ _ inferInstance
  exact ⟨(asIso ((t'.coh (n + r)).map (G.map ((t.truncLEι n).app F)))).symm ≪≫
    asIso ((t'.coh (n + r)).map (G.map ((t.cohπ n).app F))) ≪≫
      (asIso ((t'.cohπ (n + r)).app _)).symm ≪≫ asIso ((t'.truncLEι (n + r)).app _)⟩

/-! ### The theorem of Deligne and the normalized splitting -/

variable [IsTriangulated C] [IsTriangulated C'] {G : C ⥤ C'} [G.Additive] [G.CommShift ℤ] {r : ℤ}

/-- **The hypothesis of Deligne's theorem is preserved by a functor that is exact on `F`.** The
centre `c` becomes `c + r`. -/
theorem IsLefschetz.map_of_isExactOn (hη : t.IsLefschetz η c) (hF : t.bounded F)
    (hG : IsExactOn t t' G r F) : t'.IsLefschetz (η.map G) (c + r) :=
  hη.mapOfObj hF G r hG.isLE hG.isGE

/-- **The normalized splitting is mapped to the normalized splitting** by a functor that is exact on
`F`: the functor carries the projection of `F` to `H^n(F)` to the projection of `G(F)` to
`H^{n + r}(G(F))`, both as endomorphisms. -/
theorem Splitting.IsNormalized.map_proj_comp_ι [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ]
    [Linear ℚ C'] [∀ n : ℤ, (shiftFunctor C' n).Linear ℚ] {hF : t.bounded F}
    (hη : t.IsLefschetz η c) (hG : IsExactOn t t' G r F) {s : t.Splitting F}
    (hs : s.IsNormalized hF η) {hF' : t'.bounded (G.obj F)} {s' : t'.Splitting (G.obj F)}
    (hs' : s'.IsNormalized hF' (η.map G)) (n : ℤ) :
    G.map (s.proj hF n ≫ s.ι n) = s'.proj hF' (n + r) ≫ s'.ι (n + r) := by
  have h1 := DegreeDecomposition.IsNormalized.mapOfObj hs G r hG.isLE hG.isGE
  have h2 := h1.π_comp_ι_eq (hη.map_of_isExactOn hF hG) hs' (n + r)
  have h3 (m : ℤ) (hm : m = n) : G.map (s.proj hF n ≫ s.ι n) =
      G.map ((s.decomposition hF).π m) ≫ G.map ((s.decomposition hF).ι m) := by
    subst hm
    exact G.map_comp _ _
  exact (h3 (n + r - r) (add_sub_cancel_right n r)).trans h2

end Triangulated.TStructure

end CategoryTheory
