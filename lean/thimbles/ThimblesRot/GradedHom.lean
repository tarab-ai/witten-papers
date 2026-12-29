-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.SerrePair

/-!
# Graded Hom in a triangulated category: vanishing, bijections and lines

* `Van A B`: `Hom(A, B[n]) = 0` for all `n`.
* `Bij Z φ`, `CoBij φ Z`: `φ` induces a bijection of `Hom(Z[n], -)`, of `Hom(-, Z[n])`, for all `n`.
* `Line κ A Z m`: `Hom(A, Z[n])` is a line for `n = m` and zero for `n ≠ m`.
-/

universe v u w

open CategoryTheory Pretriangulated Limits

namespace Thimbles.Rot

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `Hom(A, B[n]) = 0` for all `n`. -/
def Van (A B : C) : Prop := ∀ (n : ℤ) (f : A ⟶ B⟦n⟧), f = 0

omit [HasZeroObject C] [Pretriangulated C] in
lemma Van.both {A B : C} (h : Van A B) (m n : ℤ) (f : A⟦m⟧ ⟶ B⟦n⟧) : f = 0 := by
  let e : A ≅ (A⟦m⟧)⟦-m⟧ := (shiftShiftNeg A m).symm
  have h1 : e.hom ≫ f⟦-m⟧' ≫ ((shiftFunctorAdd C n (-m)).app B).inv = 0 := h _ _
  have h2 : f⟦-m⟧' = 0 := by
    rw [← cancel_epi e.hom, ← cancel_mono ((shiftFunctorAdd C n (-m)).app B).inv, Category.assoc, h1]
    simp
  exact (shiftFunctor C (-m)).map_injective (by rw [h2, Functor.map_zero])

omit [HasZeroObject C] [Pretriangulated C] in
lemma Van.left {A B : C} (h : Van A B) (m : ℤ) (f : A⟦m⟧ ⟶ B) : f = 0 := by
  let e := (shiftFunctorZero C ℤ).app B
  have h1 : f ≫ e.inv = 0 := h.both m 0 _
  rw [← cancel_mono e.inv, h1, zero_comp]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma Van.zero {A B : C} (h : Van A B) (f : A ⟶ B) : f = 0 := by
  let e := (shiftFunctorZero C ℤ).app B
  have h1 : f ≫ e.inv = 0 := h 0 _
  rw [← cancel_mono e.inv, h1, zero_comp]

omit [HasZeroObject C] [Pretriangulated C] in
lemma van_of_left {A B : C} (h : ∀ (n : ℤ) (f : A⟦n⟧ ⟶ B), f = 0) : Van A B := by
  intro n f
  let e : (B⟦n⟧)⟦-n⟧ ≅ B := shiftShiftNeg B n
  have h1 : f⟦-n⟧' ≫ e.hom = 0 := h _ _
  have h2 : f⟦-n⟧' = 0 := by rw [← cancel_mono e.hom, h1, zero_comp]
  exact (shiftFunctor C (-n)).map_injective (by rw [h2, Functor.map_zero])

/-- `φ` induces bijections `Hom(Z[n], A) → Hom(Z[n], B)`. -/
def Bij (Z : C) {A B : C} (φ : A ⟶ B) : Prop :=
  ∀ n : ℤ, Function.Bijective fun f : Z⟦n⟧ ⟶ A => f ≫ φ

/-- `φ` induces bijections `Hom(B, Z[n]) → Hom(A, Z[n])`. -/
def CoBij {A B : C} (φ : A ⟶ B) (Z : C) : Prop :=
  ∀ n : ℤ, Function.Bijective fun f : B ⟶ Z⟦n⟧ => φ ≫ f

omit [HasZeroObject C] [Pretriangulated C] in
lemma bij_of_van {Z A B : C} (φ : A ⟶ B) (h1 : Van Z A) (h2 : Van Z B) : Bij Z φ := by
  intro n
  refine ⟨fun f g _ => ?_, fun g => ⟨0, ?_⟩⟩
  · rw [h1.left n f, h1.left n g]
  · rw [h2.left n g]; simp

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma coBij_of_van {Z A B : C} (φ : A ⟶ B) (h1 : Van A Z) (h2 : Van B Z) : CoBij φ Z := by
  intro n
  refine ⟨fun f g _ => ?_, fun g => ⟨0, ?_⟩⟩
  · rw [h2 n f, h2 n g]
  · rw [h1 n g]; simp

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive C] in
/-- A map `Z[n] → A[1]` is the shift of a map `Z[n-1] → A`. -/
lemma exists_shift_left {Z A : C} (n : ℤ) (g : Z⟦n⟧ ⟶ A⟦(1 : ℤ)⟧) :
    ∃ g' : Z⟦n - 1⟧ ⟶ A, g = ((shiftFunctorAdd' C (n - 1) 1 n (by ring)).app Z).hom ≫ g'⟦(1 : ℤ)⟧' := by
  obtain ⟨g', hg'⟩ := (shiftFunctor C (1 : ℤ)).map_surjective
    (((shiftFunctorAdd' C (n - 1) 1 n (by ring)).app Z).inv ≫ g)
  exact ⟨g', by rw [hg', Iso.hom_inv_id_assoc]⟩

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive C] in
/-- A map `A[1] → Z[n]` is the shift of a map `A → Z[n-1]`. -/
lemma exists_shift_right {Z A : C} (n : ℤ) (g : A⟦(1 : ℤ)⟧ ⟶ Z⟦n⟧) :
    ∃ g' : A ⟶ Z⟦n - 1⟧, g = g'⟦(1 : ℤ)⟧' ≫ ((shiftFunctorAdd' C (n - 1) 1 n (by ring)).app Z).inv := by
  obtain ⟨g', hg'⟩ := (shiftFunctor C (1 : ℤ)).map_surjective
    (g ≫ ((shiftFunctorAdd' C (n - 1) 1 n (by ring)).app Z).hom)
  exact ⟨g', by rw [hg', Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-! ### Triangles -/

section
variable {T : Triangle C} (hT : T ∈ distTriang C) {Z : C}
include hT

lemma van_three (h : Bij Z T.mor₁) : Van Z T.obj₃ := by
  refine van_of_left fun n f => ?_
  have h0 : f ≫ T.mor₃ = 0 := by
    obtain ⟨g, hg⟩ := exists_shift_left n (f ≫ T.mor₃)
    have h1 : g⟦(1 : ℤ)⟧' ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := by
      rw [← cancel_epi ((shiftFunctorAdd' C (n - 1) 1 n (by ring)).app Z).hom, ← Category.assoc, ← hg,
        Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, comp_zero, comp_zero]
    have h2 : g ≫ T.mor₁ = 0 :=
      (shiftFunctor C (1 : ℤ)).map_injective (by rw [Functor.map_comp, h1, Functor.map_zero])
    have h3 : g = 0 := (h _).1 (by simpa using h2)
    rw [hg, h3, Functor.map_zero, comp_zero]
  obtain ⟨g, rfl⟩ := T.coyoneda_exact₃ hT f h0
  obtain ⟨g', rfl⟩ := (h n).2 g
  change (g' ≫ T.mor₁) ≫ T.mor₂ = 0
  rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]

lemma van_cone (h1 : Van Z T.obj₁) (h2 : Van Z T.obj₂) : Van Z T.obj₃ :=
  van_three hT (bij_of_van _ h1 h2)

lemma bij_two (h : Van Z T.obj₁) : Bij Z T.mor₂ := by
  intro n
  constructor
  · intro f g hfg
    have h1 : (f - g) ≫ T.mor₂ = 0 := by rw [Preadditive.sub_comp, sub_eq_zero]; exact hfg
    obtain ⟨k, hk⟩ := T.coyoneda_exact₂ hT _ h1
    rw [h.left n k, zero_comp] at hk
    exact sub_eq_zero.mp hk
  · intro g
    obtain ⟨k, hk⟩ := T.coyoneda_exact₃ hT g (h.both n 1 _)
    exact ⟨k, hk.symm⟩

lemma coVan_three (h : CoBij T.mor₁ Z) : Van T.obj₃ Z := by
  intro n f
  have h0 : T.mor₂ ≫ f = 0 := (h n).1 (by
    change T.mor₁ ≫ T.mor₂ ≫ f = T.mor₁ ≫ 0
    rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp, comp_zero])
  obtain ⟨g, rfl⟩ := T.yoneda_exact₃ hT f h0
  obtain ⟨g', hg'⟩ := exists_shift_right n g
  obtain ⟨g'', rfl⟩ := (h _).2 g'
  rw [hg', Functor.map_comp, ← Category.assoc, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT,
    zero_comp, zero_comp]

lemma coVan_cone (h1 : Van T.obj₁ Z) (h2 : Van T.obj₂ Z) : Van T.obj₃ Z :=
  coVan_three hT (coBij_of_van _ h1 h2)

lemma coBij_two (h : Van T.obj₁ Z) : CoBij T.mor₂ Z := by
  intro n
  constructor
  · intro f g hfg
    have h1 : T.mor₂ ≫ (f - g) = 0 := by rw [Preadditive.comp_sub, sub_eq_zero]; exact hfg
    obtain ⟨k, hk⟩ := T.yoneda_exact₃ hT _ h1
    rw [h.both 1 n k, comp_zero] at hk
    exact sub_eq_zero.mp hk
  · intro g
    obtain ⟨k, hk⟩ := T.yoneda_exact₂ hT g (h n _)
    exact ⟨k, hk.symm⟩

lemma coBij_three (h : Van T.obj₂ Z) : CoBij T.mor₃ Z := coBij_two (rot_of_distTriang _ hT) h

end

/-! ### Lines -/

section
variable (κ : Type w) [Field κ] [Linear κ C]

/-- `Hom(A, Z[n])` is a line for `n = m` and zero for `n ≠ m`. -/
def Line (A Z : C) (m : ℤ) : Prop :=
  (∀ n ≠ m, ∀ f : A ⟶ Z⟦n⟧, f = 0) ∧
    ∃ f₀ : A ⟶ Z⟦m⟧, f₀ ≠ 0 ∧ ∀ f : A ⟶ Z⟦m⟧, ∃ c : κ, f = c • f₀

variable {κ}

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma Line.of_coBij {A B Z : C} {φ : A ⟶ B} {m : ℤ} (h : CoBij φ Z) (hB : Line κ B Z m) : Line κ A Z m := by
  obtain ⟨h0, f₀, hf₀, h1⟩ := hB
  refine ⟨fun n hn f => ?_, φ ≫ f₀, fun h2 => hf₀ ((h m).1 (h2.trans comp_zero.symm)), fun f => ?_⟩
  · obtain ⟨g, rfl⟩ := (h n).2 f
    change φ ≫ g = 0
    rw [h0 n hn g, comp_zero]
  · obtain ⟨g, rfl⟩ := (h m).2 f
    obtain ⟨c, rfl⟩ := h1 g
    exact ⟨c, Linear.comp_smul _ _ _ _ _ _⟩

omit [HasZeroObject C] [Pretriangulated C] in
lemma Line.shift [∀ n : ℤ, (shiftFunctor C n).Linear κ] {A Z : C} {m : ℤ} (h : Line κ A Z m) :
    Line κ (A⟦(1 : ℤ)⟧) Z (m + 1) := by
  obtain ⟨h0, f₀, hf₀, h1⟩ := h
  refine ⟨fun n hn f => ?_, f₀⟦(1 : ℤ)⟧' ≫ ((shiftFunctorAdd C m 1).app Z).inv, ?_, fun f => ?_⟩
  · obtain ⟨g, hg⟩ := exists_shift_right n f
    rw [hg, h0 (n - 1) (by omega) g, Functor.map_zero, zero_comp]
  · intro h
    refine hf₀ ((shiftFunctor C (1 : ℤ)).map_injective ?_)
    rw [Functor.map_zero, ← cancel_mono ((shiftFunctorAdd C m 1).app Z).inv, zero_comp]
    exact h
  · obtain ⟨g, hg⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (f ≫ ((shiftFunctorAdd C m 1).app Z).hom)
    obtain ⟨c, rfl⟩ := h1 g
    refine ⟨c, ?_⟩
    rw [← Linear.smul_comp, ← Functor.map_smul, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `a : Z → A` is a generator of `Hom(Z, A)`. -/
def Gen (κ : Type w) [Field κ] [Linear κ C] {Z A : C} (a : Z ⟶ A) : Prop :=
  a ≠ 0 ∧ ∀ f : Z ⟶ A, ∃ c : κ, f = c • a

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma bij_of_gen {Z A B : C} {φ : A ⟶ B} (hA : ∀ n ≠ 0, ∀ f : Z⟦n⟧ ⟶ A, f = 0)
    (hB : ∀ n ≠ 0, ∀ f : Z⟦n⟧ ⟶ B, f = 0) {a : Z ⟶ A} (ha : Gen κ a) (hb : Gen κ (a ≫ φ)) :
    Bij Z φ := by
  intro n
  by_cases hn : n = 0
  · subst hn
    let e := (shiftFunctorZero C ℤ).app Z
    refine ⟨fun f g hfg => ?_, fun g => ?_⟩
    · obtain ⟨c, hc⟩ := ha.2 (e.inv ≫ (f - g))
      have h1 : c • (a ≫ φ) = 0 := by
        rw [← Linear.smul_comp, ← hc, Category.assoc, Preadditive.sub_comp, sub_eq_zero.mpr hfg, comp_zero]
      rw [(smul_eq_zero.mp h1).resolve_right hb.1, zero_smul] at hc
      rw [← sub_eq_zero, ← cancel_epi e.inv, hc, comp_zero]
    · obtain ⟨c, hc⟩ := hb.2 (e.inv ≫ g)
      refine ⟨e.hom ≫ (c • a), ?_⟩
      change (e.hom ≫ (c • a)) ≫ φ = g
      rw [Category.assoc, Linear.smul_comp, ← hc, e.hom_inv_id_assoc]
  · exact ⟨fun f g _ => (hA n hn f).trans (hA n hn g).symm, fun g => ⟨0, by rw [hB n hn g]; simp⟩⟩

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma coBij_of_gen {Z A B : C} {φ : A ⟶ B} (hA : ∀ n ≠ 0, ∀ f : A ⟶ Z⟦n⟧, f = 0)
    (hB : ∀ n ≠ 0, ∀ f : B ⟶ Z⟦n⟧, f = 0) {b : B ⟶ Z} (hb : Gen κ b) (ha : Gen κ (φ ≫ b)) :
    CoBij φ Z := by
  intro n
  by_cases hn : n = 0
  · subst hn
    let e := (shiftFunctorZero C ℤ).app Z
    refine ⟨fun f g hfg => ?_, fun g => ?_⟩
    · obtain ⟨c, hc⟩ := hb.2 ((f - g) ≫ e.hom)
      have h1 : c • (φ ≫ b) = 0 := by
        rw [← Linear.comp_smul, ← hc, ← Category.assoc, Preadditive.comp_sub, sub_eq_zero.mpr hfg, zero_comp]
      rw [(smul_eq_zero.mp h1).resolve_right ha.1, zero_smul] at hc
      rw [← sub_eq_zero, ← cancel_mono e.hom, hc, zero_comp]
    · obtain ⟨c, hc⟩ := ha.2 (g ≫ e.hom)
      refine ⟨(c • b) ≫ e.inv, ?_⟩
      change φ ≫ (c • b) ≫ e.inv = g
      rw [← Category.assoc, Linear.comp_smul, ← hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  · exact ⟨fun f g _ => (hB n hn f).trans (hB n hn g).symm, fun g => ⟨0, by rw [hA n hn g]; simp⟩⟩

end

end Thimbles.Rot
