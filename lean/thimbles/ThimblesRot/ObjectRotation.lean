-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Collection

/-!
# The rotation functor on the thimbles: `Φ^(N+1) = [2]`

`Φ` is an exact autoequivalence with `Φ(T_1) = T_0` (GMW (7.131)-(7.133) for the rotation interface).
Then `Φ^(N+1) X ≅ X[2]` for every thimble `X` (`rotation_pow_thimble`).  The proof uses only that `Φ`
preserves Serre pairs: no classification of the exact functors is needed.
-/

universe v u w

open CategoryTheory Pretriangulated Limits

namespace Thimbles.Rot

variable {κ : Type w} [Field κ] {C : Type u} [Category.{v} C] [Preadditive C] [Linear κ C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### Chains of the Serre functor -/

variable (κ) in
/-- `Y` is obtained from `X` by applying the Serre functor `n` times. -/
def SerreChain : ℕ → C → C → Prop
  | 0, X, Y => Nonempty (X ≅ Y)
  | n + 1, X, Y => ∃ Z, SerreChain n X Z ∧ SerrePair κ Z Y

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma SerreChain.trans {n m : ℕ} {X Y Z : C} (h : SerreChain κ n X Y) (h' : SerreChain κ m Y Z) :
    SerreChain κ (n + m) X Z := by
  induction m generalizing Z with
  | zero =>
    obtain ⟨e⟩ := h'
    rcases n with _ | n
    · exact h.map fun e' => e' ≪≫ e
    · obtain ⟨W, h1, h2⟩ := h
      exact ⟨W, h1, h2.of_iso (Iso.refl _) e⟩
  | succ m ih =>
    obtain ⟨W, h1, h2⟩ := h'
    exact ⟨W, ih h1, h2⟩

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma SerrePair.chain {X Y : C} (h : SerrePair κ X Y) : SerreChain κ 1 X Y := ⟨X, ⟨Iso.refl _⟩, h⟩

omit [HasZeroObject C] [Pretriangulated C] in
lemma SerreChain.shift [∀ n : ℤ, (shiftFunctor C n).Linear κ] {n : ℕ} {X Y : C} (m : ℤ)
    (h : SerreChain κ n X Y) : SerreChain κ n (X⟦m⟧) (Y⟦m⟧) := by
  induction n generalizing Y with
  | zero => exact h.map fun e => (shiftFunctor C m).mapIso e
  | succ n ih =>
    obtain ⟨W, h1, h2⟩ := h
    exact ⟨_, ih h1, h2.map (shiftFunctor C m)⟩

namespace ThimbleCollection

variable {N : ℕ} (D : ThimbleCollection κ C N) [∀ n : ℤ, (shiftFunctor C n).Linear κ]
  (hgen : Generates D.Q N)

lemma exists_even' {a : ℕ} (ha : a < N) (he : Even a) : ∃ W : C, Nonempty (D.EvenDual a W) := by
  rcases a with _ | q
  · exact ⟨_, ⟨D.evenDualZero ha⟩⟩
  · obtain ⟨W, W', -⟩ := D.exists_even ha (by rwa [Nat.even_add_one] at he)
    exact ⟨W, ⟨W'⟩⟩

lemma exists_odd' {a : ℕ} (ha : a + 1 < N) (he : Even a) : ∃ W : C, Nonempty (D.OddDual a W) := by
  obtain ⟨V, ⟨V'⟩⟩ := D.exists_even' (show a < N by omega) he
  obtain ⟨W, W', -⟩ := exists_odd ha he V'
  exact ⟨W, ⟨W'⟩⟩

include hgen

omit [∀ n : ℤ, (shiftFunctor C n).Linear κ] in
/-- `S(T_k[k]) = T_(k+1)[k+1]`. -/
lemma serrePair_even {p : ℕ} (hp : Even p) (h2 : p + 2 < N) : SerrePair κ (D.Q p) (D.Q (p + 2)) := by
  obtain ⟨tr, htr⟩ : ∃ tr : (D.Q p ⟶ D.Q (p + 2)) →ₗ[κ] κ, tr (D.α p ≫ D.α (p + 1)) ≠ 0 := by
    by_contra h
    push Not at h
    exact (D.gen_αα p hp h2).1 ((Module.forall_dual_apply_eq_zero_iff κ _).mp h)
  refine serrePair_of_generators hgen tr fun q hq n => ?_
  by_cases hn : n = 0
  · subst hn
    refine serre_iso tr ((shiftFunctorZero C ℤ).app (D.Q q)) ?_
    change Function.Bijective (serreMap tr (D.Q q))
    by_cases h : q = p
    · subst h
      exact bijective_of_span tr (𝟙 _) (D.α q ≫ D.α (q + 1)) (D.gen_id q hq).2 (D.gen_αα q hp h2).2
        (by rwa [Category.id_comp])
    by_cases h' : q = p + 1
    · subst h'
      exact bijective_of_span tr _ _ (D.gen_α p hq).2 (D.gen_α (p + 1) h2).2 htr
    by_cases h'' : q = p + 2
    · subst h''
      exact bijective_of_span tr _ (𝟙 _) (D.gen_αα p hp h2).2 (D.gen_id _ hq).2
        (by rwa [Category.comp_id])
    · refine bijective_of_zero tr ?_ ?_
      · exact (D.van (by omega) hq (by rintro (h | h | ⟨h3, h⟩) <;> omega)).zero
      · refine (D.van hq h2 ?_).zero
        rintro (h | h | ⟨h3, h⟩) <;> omega
  · exact bijective_of_zero tr (D.zero_right (by omega) hq hn) (D.zero_left hq h2 hn)

omit [∀ n : ℤ, (shiftFunctor C n).Linear κ] in
/-- For `N` even: `S(Q (N-2)) = Q (N-1)`. -/
lemma serrePair_top {p : ℕ} (hp : Even p) (h2 : p + 2 = N) : SerrePair κ (D.Q p) (D.Q (p + 1)) := by
  obtain ⟨tr, htr⟩ : ∃ tr : (D.Q p ⟶ D.Q (p + 1)) →ₗ[κ] κ, tr (D.α p) ≠ 0 := by
    by_contra h
    push Not at h
    exact (D.gen_α p (by omega)).1 ((Module.forall_dual_apply_eq_zero_iff κ _).mp h)
  refine serrePair_of_generators hgen tr fun q hq n => ?_
  by_cases hn : n = 0
  · subst hn
    refine serre_iso tr ((shiftFunctorZero C ℤ).app (D.Q q)) ?_
    change Function.Bijective (serreMap tr (D.Q q))
    by_cases h : q = p
    · subst h
      exact bijective_of_span tr (𝟙 _) (D.α q) (D.gen_id q hq).2 (D.gen_α q (by omega)).2
        (by rwa [Category.id_comp])
    by_cases h' : q = p + 1
    · subst h'
      exact bijective_of_span tr _ (𝟙 _) (D.gen_α p hq).2 (D.gen_id _ hq).2 (by rwa [Category.comp_id])
    · refine bijective_of_zero tr ?_ ?_
      · exact (D.van (by omega) hq (by rintro (h | h | ⟨h3, h⟩) <;> omega)).zero
      · refine (D.van hq (by omega) ?_).zero
        rintro (h | h | ⟨h3, h⟩)
        · omega
        · omega
        · obtain rfl : p = q + 1 := by omega
          rw [Nat.even_add_one] at hp; exact hp h3
  · exact bijective_of_zero tr (D.zero_right (by omega) hq hn) (D.zero_left hq (by omega) hn)

/-- `S(Q (N-1)) = W (N-1)`. -/
lemma serrePair_last {q : ℕ} (hq : q + 1 = N) {W : C} (W' : D.Dual q W) : SerrePair κ (D.Q q) W :=
  (W'.serrePair (by omega) hgen (m := 0)
    (fun p hp hpq => D.van (by omega) hp (by rintro (h | h | ⟨h3, h⟩) <;> omega))
    (D.line_self (by omega))).of_iso (Iso.refl _) ((shiftFunctorZero C ℤ).app W)

/-- `S(W (a+1)) = W (a-1)[2]`. -/
lemma serrePair_odd {a b : ℕ} (hb : b + 2 = a) (ha : a + 1 < N) {W U : C} (W' : D.OddDual a W)
    (U' : D.Dual (b + 1) U) : SerrePair κ W (U⟦(2 : ℤ)⟧) := by
  refine U'.serrePair (by omega) hgen (fun p hp hpq => ?_) (W'.line _ (by omega))
  rcases lt_trichotomy p a with h | h | h
  · exact W'.low p (by omega)
  · subst h; exact W'.self (by omega)
  · exact W'.high p hp h

/-- `S(W 1) = Q 0[1]`. -/
lemma serrePair_one (hN : 1 < N) {W : C} (W' : D.OddDual 0 W) : SerrePair κ W ((D.Q 0)⟦(1 : ℤ)⟧) :=
  D.dualZero.serrePair (by omega) hgen (fun p hp hpq => W'.high p hp (by omega)) (W'.line_zero rfl)

/-- For `N` odd: `S(W (N-1)) = W (N-2)[1]`. -/
lemma serrePair_even_top {a b : ℕ} (hb : b + 2 = a) (ha : a + 1 = N) {W U : C} (W' : D.EvenDual a W)
    (U' : D.Dual (b + 1) U) : SerrePair κ W (U⟦(1 : ℤ)⟧) := by
  refine U'.serrePair (by omega) hgen (fun p hp hpq => ?_) (W'.line _ (by omega))
  rcases lt_trichotomy p a with h | h | h
  · exact W'.low p (by omega)
  · subst h; exact W'.self (by omega)
  · omega

omit [∀ n : ℤ, (shiftFunctor C n).Linear κ] in
lemma chain_up {k : ℕ} (hk : 2 * k < N) : SerreChain κ k (D.Q 0) (D.Q (2 * k)) := by
  induction k with
  | zero => exact ⟨Iso.refl _⟩
  | succ k ih => exact ⟨_, ih (by omega), D.serrePair_even hgen (by simp) (by omega)⟩

lemma chain_down {k : ℕ} (hk : 2 * k + 1 < N) {W : C} (W' : D.OddDual (2 * k) W) :
    SerreChain κ (k + 1) W ((D.Q 0)⟦(2 * k + 1 : ℤ)⟧) := by
  induction k generalizing W with
  | zero =>
    simpa using (D.serrePair_one hgen (by omega) W').chain
  | succ k ih =>
    obtain ⟨U, ⟨U'⟩⟩ := D.exists_odd' (a := 2 * k) (by omega) (by simp)
    have h1 := (D.serrePair_odd hgen (b := 2 * k) (by omega) hk W' U'.toDual).chain
    have h2 := h1.trans ((ih (by omega) U').shift 2)
    rw [Nat.add_comm] at h2
    refine (h2.trans (m := 0) ⟨?_⟩)
    exact ((shiftFunctorAdd' C _ _ _ (by push_cast; ring)).app (D.Q 0)).symm

/-- **The Serre functor of the thimbles of `T^N`** satisfies `S^(N+1) (Q 0) = Q 0[N-1]`. -/
theorem serreChain_total (hN : 1 < N) : SerreChain κ (N + 1) (D.Q 0) ((D.Q 0)⟦(N - 1 : ℤ)⟧) := by
  obtain ⟨k, hk | hk⟩ := N.even_or_odd' 
  · obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    obtain ⟨W, ⟨W'⟩⟩ := D.exists_odd' (a := 2 * k) (by omega) (by simp)
    have h := (((D.chain_up hgen (k := k) (by omega)).trans
      (D.serrePair_top hgen (p := 2 * k) (by simp) (by omega)).chain).trans
      (D.serrePair_last hgen (by omega) W'.toDual).chain).trans (D.chain_down hgen (by omega) W')
    have h' := h.trans (m := 0) ⟨eqToIso (congrArg (fun n : ℤ => (D.Q 0)⟦n⟧)
      (show (2 * k + 1 : ℤ) = N - 1 by rw [hk]; push_cast; ring))⟩
    convert h' using 1
    omega
  · obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    obtain ⟨V, ⟨V'⟩⟩ := D.exists_even' (a := 2 * (k + 1)) (by omega) (by simp)
    obtain ⟨W, ⟨W'⟩⟩ := D.exists_odd' (a := 2 * k) (by omega) (by simp)
    have h := (((D.chain_up hgen (k := k + 1) (by omega)).trans
      (D.serrePair_last hgen (by omega) V'.toDual).chain).trans
      (D.serrePair_even_top hgen (b := 2 * k) (by omega) (by omega) V' W'.toDual).chain).trans
      ((D.chain_down hgen (by omega) W').shift 1)
    have h' := h.trans (m := 0) ⟨((shiftFunctorAdd' C _ _ (N - 1 : ℤ)
      (by rw [hk]; push_cast; ring)).app (D.Q 0)).symm⟩
    convert h' using 1
    omega

end ThimbleCollection

/-! ### Exact autoequivalences -/

/-- An exact `κ`-linear autoequivalence, in the weak sense that is needed: it commutes with the shifts on
objects, and it sends distinguished triangles to distinguished triangles with some third map. -/
structure ExactAut (κ : Type w) [Field κ] [Linear κ C] (F : C ⥤ C) : Prop where
  equiv : F.IsEquivalence
  add : F.Additive
  lin : F.Linear κ
  shift : ∀ X (n : ℤ), Nonempty (F.obj (X⟦n⟧) ≅ (F.obj X)⟦n⟧)
  tri : ∀ T ∈ distTriang C, ∃ h, Triangle.mk (F.map T.mor₁) (F.map T.mor₂) h ∈ distTriang C

/-- A triangulated functor that is an equivalence is an exact autoequivalence. -/
lemma ExactAut.of_isTriangulated (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] [F.Linear κ]
    [F.IsEquivalence] : ExactAut κ F where
  equiv := inferInstance
  add := inferInstance
  lin := inferInstance
  shift X n := ⟨(F.commShiftIso n).app X⟩
  tri T hT := ⟨_, F.map_distinguished T hT⟩

/-- The powers of a functor. -/
def fpow (F : C ⥤ C) : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | n + 1 => F ⋙ fpow F n

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Linear κ C] in
lemma fpow_obj (F : C ⥤ C) (n : ℕ) (X : C) : (fpow F n).obj X = F.obj^[n] X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact ih _

lemma ExactAut.pow {F : C ⥤ C} (hF : ExactAut κ F) (n : ℕ) : ExactAut κ (fpow F n) := by
  induction n with
  | zero => exact ⟨inferInstanceAs (𝟭 C).IsEquivalence, inferInstanceAs (𝟭 C).Additive,
      inferInstanceAs ((𝟭 C).Linear κ), fun X n => ⟨Iso.refl _⟩, fun T hT => ⟨T.mor₃, hT⟩⟩
  | succ n ih =>
    have := hF.equiv; have := hF.add; have := hF.lin
    have := ih.equiv; have := ih.add; have := ih.lin
    refine ⟨inferInstanceAs (F ⋙ fpow F n).IsEquivalence, inferInstanceAs (F ⋙ fpow F n).Additive,
      inferInstanceAs ((F ⋙ fpow F n).Linear κ), fun X m => ?_, fun T hT => ?_⟩
    · obtain ⟨e⟩ := hF.shift X m
      obtain ⟨e'⟩ := ih.shift (F.obj X) m
      exact ⟨(fpow F n).mapIso e ≪≫ e'⟩
    · obtain ⟨h, h1⟩ := hF.tri T hT
      exact ih.tri _ h1

/-- `F` is the shift by `2` on `X`. -/
def IsShiftTwo (F : C ⥤ C) (X : C) : Prop := Nonempty (F.obj X ≅ X⟦(2 : ℤ)⟧)

section
variable [∀ n : ℤ, (shiftFunctor C n).Linear κ]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor C n).Linear κ] [Linear κ C] [Preadditive C] in
lemma isShiftTwo_of_iso {F : C ⥤ C} {X Y : C} (e : X ≅ Y) (h : IsShiftTwo F X) : IsShiftTwo F Y :=
  h.map fun e' => F.mapIso e.symm ≪≫ e' ≪≫ (shiftFunctor C (2 : ℤ)).mapIso e

omit [∀ n : ℤ, (shiftFunctor C n).Linear κ] in
lemma isShiftTwo_of_shift {F : C ⥤ C} (hF : ExactAut κ F) {X : C} {m : ℤ} (h : IsShiftTwo F (X⟦m⟧)) :
    IsShiftTwo F X := by
  obtain ⟨e⟩ := h
  obtain ⟨e1⟩ := hF.shift X m
  exact ⟨(shiftShiftNeg _ m).symm ≪≫ (shiftFunctor C (-m)).mapIso (e1.symm ≪≫ e ≪≫ shiftComm X m 2) ≪≫
    shiftShiftNeg _ m⟩

lemma isShiftTwo_of_serre {F : C ⥤ C} (hF : ExactAut κ F) {X Y : C} (h : SerrePair κ X Y)
    (hX : IsShiftTwo F X) : IsShiftTwo F Y := by
  have := hF.equiv; have := hF.add; have := hF.lin
  obtain ⟨e⟩ := hX
  exact ((h.map F).of_iso e (Iso.refl _)).unique (h.map (shiftFunctor C (2 : ℤ)))

lemma isShiftTwo_of_chain {F : C ⥤ C} (hF : ExactAut κ F) {n : ℕ} {X Y : C} (h : SerreChain κ n X Y)
    (hX : IsShiftTwo F X) : IsShiftTwo F Y := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨e⟩ := h
    exact isShiftTwo_of_iso e hX
  | succ n ih =>
    obtain ⟨Z, h1, h2⟩ := h
    exact isShiftTwo_of_serre hF h2 (ih h1)

/-- If `F` is the shift by `2` on the second and the third object of a triangle whose second map generates the
line `Hom(X₂, X₃)`, then also on the first. -/
lemma isShiftTwo_of_triangle {F : C ⥤ C} (hF : ExactAut κ F) {T : Triangle C} (hT : T ∈ distTriang C)
    (hg : Gen κ T.mor₂) (h2 : IsShiftTwo F T.obj₂) (h3 : IsShiftTwo F T.obj₃) : IsShiftTwo F T.obj₁ := by
  have := hF.equiv; have := hF.add; have := hF.lin
  obtain ⟨e2⟩ := h2
  obtain ⟨e3⟩ := h3
  obtain ⟨h, hF1⟩ := hF.tri T hT
  have hS := Triangle.shift_distinguished T hT 2
  obtain ⟨f, hf⟩ := (shiftFunctor C (2 : ℤ)).map_surjective (e2.inv ≫ F.map T.mor₂ ≫ e3.hom)
  obtain ⟨c, rfl⟩ := hg.2 f
  have h4 : F.map T.mor₂ ≫ e3.hom = c • (e2.hom ≫ T.mor₂⟦(2 : ℤ)⟧') := by
    rw [← Linear.comp_smul, ← Functor.map_smul, hf, e2.hom_inv_id_assoc]
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h4
    have h5 : F.map T.mor₂ = 0 := by rw [← cancel_mono e3.hom, h4, zero_comp]
    exact hg.1 (F.map_injective (by rw [h5, Functor.map_zero]))
  let T' := (Triangle.shiftFunctor C 2).obj T
  have hm : T'.mor₂ = T.mor₂⟦(2 : ℤ)⟧' := by
    change (Int.negOnePow 2 : ℤˣ) • T.mor₂⟦(2 : ℤ)⟧' = _
    rw [Int.negOnePow_even 2 (by decide), one_smul]
  obtain ⟨a, h6, h7⟩ := complete_distinguished_triangle_morphism₁ _ T' hF1 hS e2.hom (c⁻¹ • e3.hom) (by
    rw [hm]
    change F.map T.mor₂ ≫ (c⁻¹ • e3.hom) = _
    rw [Linear.comp_smul, h4, smul_smul, inv_mul_cancel₀ hc, one_smul])
  let φ : Triangle.mk (F.map T.mor₁) (F.map T.mor₂) h ⟶ T' :=
    { hom₁ := a, hom₂ := e2.hom, hom₃ := c⁻¹ • e3.hom, comm₁ := h6
      comm₂ := by
        rw [hm]
        change F.map T.mor₂ ≫ (c⁻¹ • e3.hom) = _
        rw [Linear.comp_smul, h4, smul_smul, inv_mul_cancel₀ hc, one_smul]
      comm₃ := h7 }
  have h8 : IsIso φ.hom₃ := by
    refine ⟨c • e3.inv, ?_, ?_⟩
    · change (c⁻¹ • e3.hom) ≫ (c • e3.inv) = _
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, e3.hom_inv_id]; rfl
    · change (c • e3.inv) ≫ (c⁻¹ • e3.hom) = _
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, e3.inv_hom_id]; rfl
  have h9 : IsIso φ.hom₁ := isIso₁_of_isIso₂₃ φ hF1 hS (inferInstanceAs (IsIso e2.hom)) h8
  exact ⟨@asIso _ _ _ _ φ.hom₁ h9⟩

end

namespace ThimbleCollection

variable {N : ℕ} (D : ThimbleCollection κ C N) [∀ n : ℤ, (shiftFunctor C n).Linear κ]
  (hgen : Generates D.Q N) {F : C ⥤ C} (hF : ExactAut κ F)

omit [HasZeroObject C] [Pretriangulated C] in
lemma step_down [HasZeroObject C] [Pretriangulated C] (hF : ExactAut κ F) {X₀ X₁ : C} (h : SerrePair κ X₀ X₁)
    (h1 : Nonempty (F.obj X₁ ≅ X₀⟦(1 : ℤ)⟧)) {n : ℕ} {Y Y' : C} (hY : SerreChain κ n X₀ Y)
    (hY' : SerrePair κ Y Y') : Nonempty (F.obj Y' ≅ Y⟦(1 : ℤ)⟧) := by
  have := hF.equiv; have := hF.add; have := hF.lin
  induction n generalizing Y Y' with
  | zero =>
    obtain ⟨e⟩ := hY
    obtain ⟨e1⟩ := h1
    obtain ⟨e2⟩ := h.unique (hY'.of_iso e.symm (Iso.refl _))
    exact ⟨F.mapIso e2.symm ≪≫ e1 ≪≫ (shiftFunctor C (1 : ℤ)).mapIso e⟩
  | succ n ih =>
    obtain ⟨Z, h2, h3⟩ := hY
    obtain ⟨e⟩ := ih h2 h3
    exact ((hY'.map F).of_iso e (Iso.refl _)).unique (h3.map (shiftFunctor C (1 : ℤ)))

lemma pow_chain (hF : ExactAut κ F) {X₀ X₁ : C} (h : SerrePair κ X₀ X₁)
    (h1 : Nonempty (F.obj X₁ ≅ X₀⟦(1 : ℤ)⟧)) {n : ℕ} {Y : C} (hY : SerreChain κ n X₀ Y) :
    Nonempty ((fpow F n).obj Y ≅ X₀⟦(n : ℤ)⟧) := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨e⟩ := hY
    exact ⟨e.symm ≪≫ ((shiftFunctorZero C ℤ).app X₀).symm⟩
  | succ n ih =>
    obtain ⟨Z, h2, h3⟩ := hY
    obtain ⟨e⟩ := step_down hF h h1 h2 h3
    obtain ⟨e1⟩ := ih h2
    obtain ⟨e2⟩ := (hF.pow n).shift Z 1
    exact ⟨(fpow F n).mapIso e ≪≫ e2 ≪≫ (shiftFunctor C (1 : ℤ)).mapIso e1 ≪≫
      ((shiftFunctorAdd' C (n : ℤ) 1 ((n + 1 : ℕ) : ℤ) (by push_cast; ring)).app X₀).symm⟩

include hgen hF

/-- `F^(N+1) (Q 0) = Q 0[2]`. -/
lemma rotation_pow_zero (hN : 1 < N) {X₁ : C} (h : SerrePair κ (D.Q 0) X₁)
    (h1 : Nonempty (F.obj X₁ ≅ (D.Q 0)⟦(1 : ℤ)⟧)) : IsShiftTwo (fpow F (N + 1)) (D.Q 0) := by
  obtain ⟨e⟩ := pow_chain hF h h1 (D.serreChain_total hgen hN)
  obtain ⟨e1⟩ := (hF.pow (N + 1)).shift (D.Q 0) (N - 1)
  have e2 := (shiftFunctor C (-(N - 1) : ℤ)).mapIso (e1.symm ≪≫ e)
  exact ⟨(shiftShiftNeg _ _).symm ≪≫ e2 ≪≫
    ((shiftFunctorAdd' C _ _ 2 (by push_cast; ring)).app (D.Q 0)).symm⟩

/-- **`Φ^(N+1) = [2]` on every thimble.**  Here `h1` says `Φ(S(Q 0)) = Q 0[1]`; see `rotation_pow_thimble`. -/
theorem rotation_pow (hN : 1 < N) {X₁ : C} (h : SerrePair κ (D.Q 0) X₁)
    (h1 : Nonempty (F.obj X₁ ≅ (D.Q 0)⟦(1 : ℤ)⟧)) : ∀ p < N, IsShiftTwo (fpow F (N + 1)) (D.Q p) := by
  have hG := hF.pow (N + 1)
  set G := fpow F (N + 1)
  have h0 : IsShiftTwo G (D.Q 0) := D.rotation_pow_zero hgen hF hN h h1
  have hev : ∀ k, 2 * k < N → IsShiftTwo G (D.Q (2 * k)) := fun k hk =>
    isShiftTwo_of_chain hG (D.chain_up hgen hk) h0
  have hlast : IsShiftTwo G (D.Q (N - 1)) := by
    obtain ⟨k, hk | hk⟩ := N.even_or_odd'
    · have h2 := isShiftTwo_of_serre hG (D.serrePair_top hgen (p := 2 * (k - 1)) (by simp) (by omega))
        (hev (k - 1) (by omega))
      rwa [show 2 * (k - 1) + 1 = N - 1 by omega] at h2
    · have h2 := hev k (by omega)
      rwa [show 2 * k = N - 1 by omega] at h2
  -- downwards: `W (2k+1)` and `Q (2k+1)`
  have key : ∀ m k, N = 2 * k + 2 + m → IsShiftTwo G (D.Q (2 * k + 1)) ∧
      ∀ W : C, D.OddDual (2 * k) W → IsShiftTwo G W := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      rcases m with _ | _ | m
      · have h2 : IsShiftTwo G (D.Q (2 * k + 1)) := by
          rwa [show N - 1 = 2 * k + 1 by omega] at hlast
        exact ⟨h2, fun W W' => isShiftTwo_of_serre hG (D.serrePair_last hgen (by omega) W'.toDual) h2⟩
      · -- `N = 2k+3`: the top place `2k+2` is even
        obtain ⟨V, V', v, hV⟩ := D.exists_even (q := 2 * k + 1) (by omega) (by simp)
        have hQ : IsShiftTwo G (D.Q (2 * k + 1 + 1)) := hev (k + 1) (by omega)
        have hVs : IsShiftTwo G V :=
          isShiftTwo_of_serre hG (D.serrePair_last hgen (by omega) V'.toDual) hQ
        refine ⟨isShiftTwo_of_triangle hG hV (V'.gen_g (by omega)) hQ hVs, fun W W' => ?_⟩
        have h3 := isShiftTwo_of_serre hG
          (D.serrePair_even_top hgen (b := 2 * k) (by omega) (by omega) V' W'.toDual) hVs
        exact isShiftTwo_of_shift hG h3
      · obtain ⟨h2, h3⟩ := ih m (by omega) (k + 1) (by omega)
        obtain ⟨V, V', v, hV⟩ := D.exists_even (q := 2 * k + 1) (by omega) (by simp)
        obtain ⟨U, U', γ, u, hU⟩ := exists_odd (a := 2 * k + 1 + 1) (by omega)
          (by rw [Nat.even_add_one]; simp) V'
        have hUs : IsShiftTwo G U := h3 U U'
        have hVs : IsShiftTwo G V := isShiftTwo_of_triangle hG hU (U'.gen_g (by omega)) h2 hUs
        have hQ : IsShiftTwo G (D.Q (2 * k + 1 + 1)) := hev (k + 1) (by omega)
        refine ⟨isShiftTwo_of_triangle hG hV (V'.gen_g (by omega)) hQ hVs, fun W W' => ?_⟩
        have h4 := isShiftTwo_of_serre hG
          (D.serrePair_odd hgen (b := 2 * k) (by omega) (by omega) U' W'.toDual) hUs
        exact isShiftTwo_of_shift hG h4
  intro p hp
  obtain ⟨k, hk | hk⟩ := p.even_or_odd'
  · rw [hk]; exact hev k (by omega)
  · rw [hk]; exact (key (N - 2 * k - 2) k (by omega)).1

/-- **Theorem (objects).**  Let `Φ` be an exact autoequivalence of a triangulated category which is generated by
the thimbles of `T^N`, `N ≥ 2`.  If `Φ(T_1) = T_0`, then `Φ^(N+1) T = T[2]` for every thimble `T`.

`T_1` is `Q 2[-1]` for `N ≥ 3`, and it is `T_(F_1) = Q 1[-1]` for `N = 2`. -/
theorem rotation_pow_thimble (hN : 1 < N)
    (h1 : Nonempty (F.obj ((D.Q (if N = 2 then 1 else 2))⟦(-1 : ℤ)⟧) ≅ D.Q 0)) :
    ∀ p < N, IsShiftTwo (fpow F (N + 1)) (D.Q p) := by
  refine D.rotation_pow hgen hF hN (X₁ := D.Q (if N = 2 then 1 else 2)) ?_ ?_
  · split_ifs with h
    · exact D.serrePair_top hgen (p := 0) (by simp) (by omega)
    · exact D.serrePair_even hgen (p := 0) (by simp) (by omega)
  · obtain ⟨e⟩ := h1
    obtain ⟨e1⟩ := hF.shift (D.Q (if N = 2 then 1 else 2)) (-1)
    exact ⟨(shiftNegShift _ (1 : ℤ)).symm ≪≫ (shiftFunctor C (1 : ℤ)).mapIso (e1.symm ≪≫ e)⟩

end ThimbleCollection

end Thimbles.Rot
