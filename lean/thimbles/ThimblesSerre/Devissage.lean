-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# Homomorphisms of bounded complexes up to homotopy and in the derived category

* `Good F X Y`: the triangulated functor `F` is bijective on `Hom(X⟦a⟧, Y⟦b⟧)` for all `a`, `b`.  For a given class of
  objects on one side, the objects on the other side with this property are a triangulated subcategory (`goodRight`,
  `goodLeft`).
* `bounded_mem`: a triangulated subcategory of the homotopy category of an abelian category that contains the terms of a
  bounded complex contains the complex.
* `hom_bijective`: **for bounded complexes `K`, `L` with `Ext^n(K^i, L^j) = 0` for all `i`, `j` and `n ≥ 1`, the
  homomorphisms `K → L` up to homotopy are the homomorphisms in the derived category**.
-/

universe w w' v u

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

namespace ThimblesSerre

/-! ### Triangulated functors -/

section good
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D)

omit [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D] in
lemma bijective_of_iso {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') (h : Function.Bijective fun f : X ⟶ Y => F.map f) :
    Function.Bijective fun f : X' ⟶ Y' => F.map f := by
  have h1 : (fun f : X' ⟶ Y' => F.map f) = ((F.mapIso e).homCongr (F.mapIso e')) ∘ (fun f : X ⟶ Y => F.map f) ∘
      (e.symm.homCongr e'.symm) := by
    funext f
    simp [← Functor.map_comp]
  rw [h1]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- `F` is bijective on the homomorphisms between the shifts of `X` and `Y`. -/
def Good (X Y : C) : Prop := ∀ a b : ℤ, Function.Bijective fun f : X⟦a⟧ ⟶ Y⟦b⟧ => F.map f

variable {F}

omit [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D] in
lemma Good.of_iso {X X' Y Y' : C} (h : Good F X Y) (e : X ≅ X') (e' : Y ≅ Y') : Good F X' Y' := fun a b =>
  bijective_of_iso F ((shiftFunctor C a).mapIso e) ((shiftFunctor C b).mapIso e') (h a b)

omit [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D] in
lemma Good.shift {X Y : C} (h : Good F X Y) (m n : ℤ) : Good F (X⟦m⟧) (Y⟦n⟧) := fun a b =>
  bijective_of_iso F ((shiftFunctorAdd C m a).app X) ((shiftFunctorAdd C n b).app Y) (h (m + a) (n + b))

omit [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D] in
lemma Good.bijective {X Y : C} (h : Good F X Y) : Function.Bijective fun f : X ⟶ Y => F.map f :=
  bijective_of_iso F ((shiftFunctorZero C ℤ).app X) ((shiftFunctorZero C ℤ).app Y) (h 0 0)

variable [F.CommShift ℤ] [F.IsTriangulated]

/-- The five lemma in the second variable. -/
lemma bijective_mid₂ {X : C} (T : Triangle C) (hT : T ∈ distTriang C)
    (h₀ : Function.Surjective fun f : X ⟶ T.obj₃⟦(-1 : ℤ)⟧ => F.map f)
    (h₁ : Function.Bijective fun f : X ⟶ T.obj₁ => F.map f)
    (h₃ : Function.Bijective fun f : X ⟶ T.obj₃ => F.map f)
    (h₄ : Function.Injective fun f : X ⟶ T.obj₁⟦(1 : ℤ)⟧ => F.map f) :
    Function.Bijective fun f : X ⟶ T.obj₂ => F.map f := by
  have hFT := F.map_distinguished T hT
  have hT' := inv_rot_of_distTriang T hT
  have hFT' := F.map_distinguished _ hT'
  constructor
  · refine (injective_iff_map_eq_zero (F.mapAddHom : (X ⟶ T.obj₂) →+ _)).mpr fun f (hf : F.map f = 0) => ?_
    have h5 : f ≫ T.mor₂ = 0 := h₃.1 (by
      change F.map _ = F.map 0
      rw [F.map_comp, hf, zero_comp, F.map_zero])
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ T hT f h5
    rw [F.map_comp] at hf
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ hFT' (F.map g) hf
    obtain ⟨k', rfl⟩ := h₀ k
    have h6 : g = k' ≫ T.invRotate.mor₁ := h₁.1 (by
      change F.map _ = F.map _
      rw [F.map_comp]
      exact hk)
    rw [h6, Category.assoc]
    exact (congrArg (k' ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT')).trans comp_zero
  · intro φ
    obtain ⟨b, hb⟩ := h₃.2 (φ ≫ F.map T.mor₂)
    change F.map b = _ at hb
    have h5 : b ≫ T.mor₃ = 0 := h₄ (by
      change F.map _ = F.map 0
      rw [F.map_comp, hb, Category.assoc, ← F.map_comp, comp_distTriang_mor_zero₂₃ _ hT, F.map_zero, comp_zero,
        F.map_zero])
    obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₃ T hT b h5
    have h6 : (φ - F.map c) ≫ F.map T.mor₂ = 0 := by
      rw [Preadditive.sub_comp, ← F.map_comp, ← hc, hb, sub_self]
    obtain ⟨d, hd⟩ := Triangle.coyoneda_exact₂ _ hFT (φ - F.map c) h6
    obtain ⟨d', rfl⟩ := h₁.2 d
    refine ⟨c + d' ≫ T.mor₁, ?_⟩
    change F.map _ = φ
    rw [F.map_add, F.map_comp]
    exact (congrArg (F.map c + ·) hd).symm.trans (add_sub_cancel _ _)

/-- The five lemma in the first variable. -/
lemma bijective_mid₁ {Y : C} (T : Triangle C) (hT : T ∈ distTriang C)
    (h₀ : Function.Surjective fun f : T.obj₁⟦(1 : ℤ)⟧ ⟶ Y => F.map f)
    (h₁ : Function.Bijective fun f : T.obj₁ ⟶ Y => F.map f)
    (h₃ : Function.Bijective fun f : T.obj₃ ⟶ Y => F.map f)
    (h₄ : Function.Injective fun f : T.obj₃⟦(-1 : ℤ)⟧ ⟶ Y => F.map f) :
    Function.Bijective fun f : T.obj₂ ⟶ Y => F.map f := by
  have hFT := F.map_distinguished T hT
  have hT' := inv_rot_of_distTriang T hT
  have hT'' := rot_of_distTriang T hT
  have hFT'' := F.map_distinguished _ hT''
  constructor
  · refine (injective_iff_map_eq_zero (F.mapAddHom : (T.obj₂ ⟶ Y) →+ _)).mpr fun f (hf : F.map f = 0) => ?_
    have h5 : T.mor₁ ≫ f = 0 := h₁.1 (by
      change F.map _ = F.map 0
      rw [F.map_comp, hf, comp_zero, F.map_zero])
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f h5
    rw [F.map_comp] at hf
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hFT'' (F.map g) hf
    obtain ⟨k', rfl⟩ := h₀ k
    have h6 : g = T.mor₃ ≫ k' := h₃.1 (by
      change F.map _ = F.map _
      rw [F.map_comp]
      exact hk)
    rw [h6, ← Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, zero_comp]
  · intro φ
    obtain ⟨b, hb⟩ := h₁.2 (F.map T.mor₁ ≫ φ)
    change F.map b = _ at hb
    have h5 : T.invRotate.mor₁ ≫ b = 0 := h₄ (by
      change F.map _ = F.map 0
      rw [F.map_comp, hb, ← Category.assoc, ← F.map_comp]
      have h7 : T.invRotate.mor₁ ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
      rw [h7, F.map_zero, zero_comp, F.map_zero])
    obtain ⟨c, hc'⟩ : ∃ c : T.obj₂ ⟶ Y, b = T.mor₁ ≫ c := Triangle.yoneda_exact₂ _ hT' b h5
    have h6 : F.map T.mor₁ ≫ (φ - F.map c) = 0 := by
      rw [Preadditive.comp_sub, ← F.map_comp, ← hc', hb, sub_self]
    obtain ⟨d, hd⟩ := Triangle.yoneda_exact₂ _ hFT (φ - F.map c) h6
    obtain ⟨d', rfl⟩ := h₃.2 d
    refine ⟨c + T.mor₂ ≫ d', ?_⟩
    change F.map _ = φ
    rw [F.map_add, F.map_comp]
    exact (congrArg (F.map c + ·) hd).symm.trans (add_sub_cancel _ _)

variable (F)

/-- The objects `Y` such that `F` is bijective on the homomorphisms between the shifts of `X` and `Y`, for `X` in `S`. -/
def goodRight (S : ObjectProperty C) : ObjectProperty C := fun Y => ∀ X, S X → Good F X Y

/-- The objects `X` such that `F` is bijective on the homomorphisms between the shifts of `X` and `Y`, for `Y` in `S`. -/
def goodLeft (S : ObjectProperty C) : ObjectProperty C := fun X => ∀ Y, S Y → Good F X Y

instance (S : ObjectProperty C) : (goodRight F S).IsClosedUnderIsomorphisms where
  of_iso e h X hX := (h X hX).of_iso (Iso.refl _) e

instance (S : ObjectProperty C) : (goodLeft F S).IsClosedUnderIsomorphisms where
  of_iso e h Y hY := (h Y hY).of_iso e (Iso.refl _)

lemma bijective_of_isZero {X Y : C} (h : IsZero X ∨ IsZero Y) : Function.Bijective fun f : X ⟶ Y => F.map f := by
  rcases h with h | h
  · exact ⟨fun _ _ _ => h.eq_of_src _ _, fun φ => ⟨0, (F.map_isZero h).eq_of_src _ _⟩⟩
  · exact ⟨fun _ _ _ => h.eq_of_tgt _ _, fun φ => ⟨0, (F.map_isZero h).eq_of_tgt _ _⟩⟩

instance (S : ObjectProperty C) : (goodRight F S).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun X _ a b => bijective_of_isZero F (Or.inr ((shiftFunctor C b).map_isZero (isZero_zero _)))⟩
  isStableUnderShiftBy n := ⟨fun Y h X hX => ((h X hX).shift 0 n).of_iso ((shiftFunctorZero C ℤ).app X) (Iso.refl _)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ X hX a b => by
    have hT' := Triangle.shift_distinguished T hT b
    refine bijective_mid₂ _ hT' ?_ (h₁ X hX a b) (h₃ X hX a b) ?_
    · exact (bijective_of_iso F (Iso.refl _) ((shiftFunctorAdd C b (-1)).app T.obj₃) (h₃ X hX a (b + -1))).2
    · exact (bijective_of_iso F (Iso.refl _) ((shiftFunctorAdd C b 1).app T.obj₁) (h₁ X hX a (b + 1))).1

instance (S : ObjectProperty C) : (goodLeft F S).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun Y _ a b => bijective_of_isZero F (Or.inl ((shiftFunctor C a).map_isZero (isZero_zero _)))⟩
  isStableUnderShiftBy n := ⟨fun X h Y hY => ((h Y hY).shift n 0).of_iso (Iso.refl _) ((shiftFunctorZero C ℤ).app Y)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ Y hY a b => by
    have hT' := Triangle.shift_distinguished T hT a
    refine bijective_mid₁ _ hT' ?_ (h₁ Y hY a b) (h₃ Y hY a b) ?_
    · exact (bijective_of_iso F ((shiftFunctorAdd C a 1).app T.obj₁) (Iso.refl _) (h₁ Y hY (a + 1) b)).2
    · exact (bijective_of_iso F ((shiftFunctorAdd C a (-1)).app T.obj₃) (Iso.refl _) (h₃ Y hY (a + -1) b)).1

end good

/-! ### Bounded complexes -/

section bounded
variable {A : Type u} [Category.{v} A] [Abelian A]

open HomologicalComplex

/-- `K` in the homotopy category. -/
abbrev toK (K : CochainComplex A ℤ) : HomotopyCategory A (ComplexShape.up ℤ) := (HomotopyCategory.quotient _ _).obj K

/-- The object `x` in degree `n`, in the homotopy category. -/
noncomputable abbrev sgK (n : ℤ) (x : A) : HomotopyCategory A (ComplexShape.up ℤ) := (HomotopyCategory.singleFunctor A n).obj x

section
variable (K : CochainComplex A ℤ) (a : ℤ)

/-- The part of the complex in the degrees `> a`. -/
noncomputable abbrev upper : CochainComplex A ℤ := K.stupidTrunc (ComplexShape.embeddingUpIntGE (a + 1))

/-- `0 → K^{> a} → K → K^{≤ a} → 0`. -/
noncomputable abbrev cutSeq : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (a + 1))) (cokernel.π _) (cokernel.condition _)

lemma exists_index {i : ℤ} (hi : a < i) : ∃ k, (ComplexShape.embeddingUpIntGE (a + 1)).f k = i :=
  ⟨(i - (a + 1)).toNat, by change a + 1 + ((i - (a + 1)).toNat : ℤ) = i; omega⟩

lemma isZero_upper {i : ℤ} (hi : i ≤ a) : IsZero ((upper K a).X i) :=
  isZero_stupidTrunc_X _ _ _ fun k => by change a + 1 + (k : ℤ) ≠ i; omega

/-- The sequence splits in every degree. -/
noncomputable def cutSplitting (i : ℤ) : ((cutSeq K a).map (eval A _ i)).Splitting := by
  have hS : (cutSeq K a).ShortExact :=
    { exact := ShortComplex.exact_cokernel _
      mono_f := inferInstanceAs (Mono (K.ιStupidTrunc _))
      epi_g := inferInstanceAs (Epi (cokernel.π _)) }
  have hS' := hS.map_of_exact (eval A (ComplexShape.up ℤ) i)
  have h1 : ∃ r : K.X i ⟶ (upper K a).X i, (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (a + 1))).f i ≫ r = 𝟙 _ := by
    by_cases hi : a < i
    · obtain ⟨k, hk⟩ := exists_index a hi
      have := K.isIso_ιStupidTrunc_f _ hk
      exact ⟨inv ((K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (a + 1))).f i), IsIso.hom_inv_id _⟩
    · exact ⟨0, (isZero_upper K a (not_lt.mp hi)).eq_of_src _ _⟩
  exact ShortComplex.Splitting.ofExactOfRetraction _ hS'.exact h1.choose h1.choose_spec hS'.epi_g

/-- In the degrees `≤ a` the quotient has the terms of `K`. -/
lemma exists_iso_cok {i : ℤ} (hi : i ≤ a) : Nonempty (K.X i ≅ (cutSeq K a).X₃.X i) := by
  let s := cutSplitting K a i
  have h1 : IsZero ((cutSeq K a).map (eval A _ i)).X₁ := isZero_upper K a hi
  refine ⟨⟨((cutSeq K a).map (eval A _ i)).g, s.s, ?_, s.s_g⟩⟩
  have h2 := s.id
  rw [h1.eq_of_src ((cutSeq K a).map (eval A _ i)).f 0, comp_zero, zero_add] at h2
  exact h2

/-- In the degrees `> a` it is `0`. -/
lemma isZero_cok {i : ℤ} (hi : a < i) : IsZero ((cutSeq K a).X₃.X i) := by
  let s := cutSplitting K a i
  obtain ⟨k, hk⟩ := exists_index a hi
  have h1 := K.isIso_ιStupidTrunc_f _ hk
  have h2 : IsIso ((cutSeq K a).map (eval A _ i)).f := h1
  have h3 : ((cutSeq K a).map (eval A _ i)).g = 0 := by
    rw [← cancel_epi ((cutSeq K a).map (eval A _ i)).f, ShortComplex.zero, comp_zero]
  rw [IsZero.iff_id_eq_zero]
  have h4 := s.s_g
  rw [h3, comp_zero] at h4
  exact h4.symm

end

/-- **A triangulated subcategory that contains the terms of a bounded complex contains the complex.** -/
theorem bounded_mem (P : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (n : ℕ) : ∀ (a : ℤ) (K : CochainComplex A ℤ), K.IsStrictlyGE a →
      K.IsStrictlyLE (a + n - 1) → (∀ i, P (sgK i (K.X i))) → P (toK K) := by
  induction n with
  | zero =>
    intro a K h1 h2 _
    refine P.prop_of_isZero ((HomotopyCategory.quotient _ _).map_isZero ?_)
    rw [IsZero.iff_id_eq_zero]
    ext i
    have h3 : IsZero (K.X i) := by
      by_cases hi : i < a
      · exact K.isZero_of_isStrictlyGE a i hi
      · exact K.isZero_of_isStrictlyLE (a + (0 : ℕ) - 1) i (by push_cast; omega)
    exact h3.eq_of_src _ _
  | succ n ih =>
    intro a K h1 h2 hK
    refine P.ext_of_isTriangulatedClosed₂ _
      (CochainComplex.trianglehOfDegreewiseSplit_distinguished (cutSeq K a) (cutSplitting K a)) ?_ ?_
    · refine ih (a + 1) (upper K a) inferInstance ((CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi => ?_) fun i => ?_
      · obtain ⟨k, hk⟩ := exists_index a (i := i) (by omega)
        exact (K.isZero_of_isStrictlyLE (a + (n + 1 : ℕ) - 1) i (by push_cast; omega)).of_iso (K.stupidTruncXIso _ hk)
      · by_cases hi : a < i
        · obtain ⟨k, hk⟩ := exists_index a hi
          exact P.prop_of_iso ((HomotopyCategory.singleFunctor A i).mapIso (K.stupidTruncXIso _ hk).symm) (hK i)
        · exact P.prop_of_isZero ((HomotopyCategory.singleFunctor A i).map_isZero (isZero_upper K a (not_lt.mp hi)))
    · have h3 : ((cutSeq K a).X₃).IsStrictlyLE a := (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi => isZero_cok K a hi
      have h4 : ((cutSeq K a).X₃).IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi => by
        obtain ⟨e⟩ := exists_iso_cok K a (i := i) (by omega)
        exact (K.isZero_of_isStrictlyGE a i hi).of_iso e.symm
      obtain ⟨M, ⟨e⟩⟩ := CochainComplex.exists_iso_single ((cutSeq K a).X₃) a
      obtain ⟨e'⟩ := exists_iso_cok K a (i := a) le_rfl
      have e2 : K.X a ≅ M := e' ≪≫ (eval A _ a).mapIso e ≪≫ singleObjXSelf (ComplexShape.up ℤ) a M
      exact P.prop_of_iso ((HomotopyCategory.singleFunctor A a).mapIso e2 ≪≫ (HomotopyCategory.quotient _ _).mapIso e.symm)
        (hK a)

/-! ### Homomorphisms between objects in single degrees -/

variable [HasDerivedCategory.{w} A]

open DerivedCategory

/-- `Hom(x[-p], y[-q])` in the derived category is `0` for `p ≠ q` if the higher Ext groups are `0`. -/
lemma derived_single_eq_zero [HasExt.{w'} A] {x y : A} (h : ∀ n : ℕ, n ≠ 0 → ∀ α : Abelian.Ext x y n, α = 0) {p q : ℤ}
    (hpq : p ≠ q) (f : (singleFunctor A p).obj x ⟶ (singleFunctor A q).obj y) : f = 0 := by
  rcases lt_or_gt_of_ne hpq with h1 | h1
  · exact TStructure.t.zero_of_isLE_of_isGE f p q h1 inferInstance inferInstance
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, p = n + q := ⟨(p - q).toNat, by omega⟩
    refine (shiftFunctor (DerivedCategory A) p).map_injective ?_
    rw [Functor.map_zero]
    let e1 := ((singleFunctors A).shiftIso p 0 p (by omega)).app x
    let e2 := ((singleFunctors A).shiftIso p (q - p) q (by omega)).app y
    let e3 := ((singleFunctors A).shiftIso (n : ℤ) (q - p) 0 (by omega)).app y
    have h2 : ∀ g : (singleFunctor A 0).obj x ⟶ ((singleFunctor A 0).obj y)⟦(n : ℤ)⟧, g = 0 := fun g => by
      obtain ⟨α, hα⟩ := (Abelian.Ext.homEquiv (X := x) (Y := y) (n := n)).surjective g
      rw [← hα, h n (by omega) α]
      exact Abelian.Ext.zero_hom x y n
    have h3 := h2 (e1.inv ≫ (shiftFunctor (DerivedCategory A) p).map f ≫ e2.hom ≫ e3.inv)
    rw [← cancel_epi e1.inv, ← cancel_mono (e2.hom ≫ e3.inv), comp_zero, zero_comp, Category.assoc]
    exact h3

/-- **For two objects without higher Ext groups `Qh` is bijective** on the homomorphisms between their shifts. -/
theorem good_single [HasExt.{w'} A] {x y : A} (h : ∀ n : ℕ, n ≠ 0 → ∀ α : Abelian.Ext x y n, α = 0) (p q : ℤ) :
    Good (Qh (C := A)) (sgK p x) (sgK q y) := by
  have h1 : ∀ p q : ℤ, Function.Bijective fun f : sgK p x ⟶ sgK q y => (Qh (C := A)).map f := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      have h2 : Function.Surjective fun f : x ⟶ y => (HomotopyCategory.singleFunctor A p).map f := fun φ => by
        obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective φ
        obtain ⟨f, rfl⟩ := (CochainComplex.singleFunctor A p).map_surjective ψ
        exact ⟨f, rfl⟩
      have h3 : Function.Bijective fun f : x ⟶ y => (HomotopyCategory.singleFunctor A p ⋙ Qh).map f := by
        have h4 : Function.Bijective fun f : x ⟶ y => (singleFunctor A p).map f :=
          ⟨(singleFunctor A p).map_injective, (singleFunctor A p).map_surjective⟩
        have h5 : (fun f : x ⟶ y => (HomotopyCategory.singleFunctor A p ⋙ Qh).map f) =
            (((singleFunctorIsoCompQh A p).app x).homCongr ((singleFunctorIsoCompQh A p).app y)) ∘
              fun f : x ⟶ y => (singleFunctor A p).map f := by
          funext f
          exact (NatIso.naturality_1 (singleFunctorIsoCompQh A p) f).symm
        rw [h5]
        exact (Equiv.bijective _).comp h4
      refine ⟨fun f g hfg => ?_, fun φ => ?_⟩
      · obtain ⟨f, rfl⟩ := h2 f
        obtain ⟨g, rfl⟩ := h2 g
        exact congrArg _ (h3.1 hfg)
      · obtain ⟨f, hf⟩ := h3.2 φ
        exact ⟨(HomotopyCategory.singleFunctor A p).map f, hf⟩
    · have h2 : ∀ f : sgK p x ⟶ sgK q y, f = 0 := fun f => by
        obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
        have h3 : ψ = 0 := by
          refine HomologicalComplex.hom_ext _ _ fun i => ?_
          by_cases hi : i = p
          · exact (isZero_single_obj_X (ComplexShape.up ℤ) q y i (fun h => hpq (hi.symm.trans h))).eq_of_tgt _ _
          · exact (isZero_single_obj_X (ComplexShape.up ℤ) p x i hi).eq_of_src _ _
        exact (congrArg _ h3).trans (Functor.map_zero _ _ _)
      refine ⟨fun f g _ => (h2 f).trans (h2 g).symm, fun φ => ⟨0, ?_⟩⟩
      have h3 := derived_single_eq_zero h hpq (((singleFunctorIsoCompQh A p).app x).hom ≫ φ ≫ ((singleFunctorIsoCompQh A q).app y).inv)
      change Qh.map 0 = φ
      rw [Functor.map_zero, ← cancel_epi ((singleFunctorIsoCompQh A p).app x).hom,
        ← cancel_mono ((singleFunctorIsoCompQh A q).app y).inv, comp_zero, zero_comp, Category.assoc]
      exact h3.symm
  intro a b
  exact bijective_of_iso _ (((HomotopyCategory.singleFunctors A).shiftIso a (p - a) p (by omega)).app x).symm
    (((HomotopyCategory.singleFunctors A).shiftIso b (q - b) q (by omega)).app y).symm (h1 _ _)

/-- **Homomorphisms of bounded complexes.**  If `Ext^n(K^i, L^j) = 0` for all `i`, `j` and all `n ≥ 1`, then the homomorphisms
`K → L` up to homotopy are the homomorphisms in the derived category; the same holds for all shifts. -/
theorem good_bounded [HasExt.{w'} A] (K L : CochainComplex A ℤ) (a b a' b' : ℤ) (h1 : K.IsStrictlyGE a) (h2 : K.IsStrictlyLE b)
    (h1' : L.IsStrictlyGE a') (h2' : L.IsStrictlyLE b')
    (h : ∀ (i j : ℤ) (n : ℕ), n ≠ 0 → ∀ α : Abelian.Ext (K.X i) (L.X j) n, α = 0) : Good (Qh (C := A)) (toK K) (toK L) := by
  have h3 : K.IsStrictlyLE (a + (b + 1 - a).toNat - 1) := K.isStrictlyLE_of_le b _ (by omega)
  have h3' : L.IsStrictlyLE (a' + (b' + 1 - a').toNat - 1) := L.isStrictlyLE_of_le b' _ (by omega)
  have h4 : ∀ i, Good (Qh (C := A)) (sgK i (K.X i)) (toK L) := fun i =>
    bounded_mem (goodRight Qh (ObjectProperty.singleton (sgK i (K.X i)))) _ a' L h1' h3'
      (fun j X hX => by
        obtain rfl := (ObjectProperty.singleton_iff _ _).mp hX
        exact good_single (h i j) i j) _ ((ObjectProperty.singleton_iff _ _).mpr rfl)
  exact bounded_mem (goodLeft Qh (ObjectProperty.singleton (toK L))) _ a K h1 h3
    (fun i Y hY => by
      obtain rfl := (ObjectProperty.singleton_iff _ _).mp hY
      exact h4 i) _ ((ObjectProperty.singleton_iff _ _).mpr rfl)

theorem hom_bijective [HasExt.{w'} A] (K L : CochainComplex A ℤ) (a b a' b' : ℤ) (h1 : K.IsStrictlyGE a) (h2 : K.IsStrictlyLE b)
    (h1' : L.IsStrictlyGE a') (h2' : L.IsStrictlyLE b')
    (h : ∀ (i j : ℤ) (n : ℕ), n ≠ 0 → ∀ α : Abelian.Ext (K.X i) (L.X j) n, α = 0) :
    Function.Bijective fun f : toK K ⟶ toK L => (Qh (C := A)).map f :=
  (good_bounded K L a b a' b' h1 h2 h1' h2' h).bijective

end bounded

end ThimblesSerre
