/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.CategoryTheory.Shift.Linear
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.Tactic.Ring

/-!
# The ring of shifted endomorphisms

Let `C` be a preadditive category with a shift by `ℤ`, and let `X` be an object. The morphisms
`X ⟶ X⟦m⟧`, for all integers `m`, form a graded ring `ShiftedEnd X`, with the composition of
`CategoryTheory.ShiftedHom`. If `X` is an object of an abelian category, placed in degree `0` of the
derived category, this is the ring `⨁ m, Ext ^ m (X, X)`. The product `g * f` is "first `f`, then
`g`", as for `CategoryTheory.End`.

## Main definitions

* `CategoryTheory.ShiftedHom.pow f k`: the power `X ⟶ X⟦k * m⟧` of a morphism `f : X ⟶ X⟦m⟧`.
* `CategoryTheory.ShiftedEnd X`: the ring; an algebra over `R` if `C` is `R`-linear.
* `CategoryTheory.ShiftedEnd.of`: the element given by a morphism `X ⟶ X⟦m⟧`.
* `CategoryTheory.ShiftedEnd.ofHom`: the element of degree `0` given by an endomorphism of `X`, and
  `CategoryTheory.ShiftedEnd.ofEnd`, the same as a homomorphism of rings.
* `CategoryTheory.ShiftedEnd.degreeScale c`: the homomorphism that is `c ^ m` in degree `m`.
* `CategoryTheory.ShiftedEnd.map F`: the homomorphism given by a functor that commutes with the
  shift.
* `CategoryTheory.ShiftedEnd.congr e`: the isomorphism of rings given by an isomorphism `e : X ≅ Y`.

## Main results

* `CategoryTheory.ShiftedHom.exists_comp_eq_mk₀`: an isomorphism `X ⟶ Y⟦m⟧` has a two-sided inverse
  `Y ⟶ X⟦-m⟧` for the composition of shifted morphisms.
* `CategoryTheory.ShiftedEnd.exists_ofHom_eq_iff`: the endomorphisms of `X` are the part of
  degree `0`.
-/

open CategoryTheory

universe v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

namespace ShiftedHom

variable {X Y Z : C}

/-- The `k`-th power of `f : X ⟶ X⟦m⟧`, as a morphism `X ⟶ X⟦k * m⟧`. -/
noncomputable def pow {m : ℤ} (f : ShiftedHom X X m) : (k : ℕ) → ShiftedHom X X (k * m)
  | 0 => mk₀ _ (by simp) (𝟙 X)
  | k + 1 => (pow f k).comp f (by push_cast; ring)

omit [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- An isomorphism `f : X ⟶ Y⟦m⟧` has a two-sided inverse `Y ⟶ X⟦n⟧`, `n = -m`, for the composition
of shifted morphisms. -/
theorem exists_comp_eq_mk₀ {m n : ℤ} (f : ShiftedHom X Y m) [IsIso f] (hmn : n + m = 0)
    (hnm : m + n = 0) : ∃ g : ShiftedHom Y X n,
      f.comp g hmn = mk₀ 0 rfl (𝟙 X) ∧ g.comp f hnm = mk₀ 0 rfl (𝟙 Y) := by
  have key {X Y : C} {m n : ℤ} (f : ShiftedHom X Y m) (hf : IsIso f) (hmn : n + m = 0) :
      ∃ g : ShiftedHom Y X n, IsIso g ∧ f.comp g hmn = mk₀ 0 rfl (𝟙 X) := by
    let a : X ⟶ (X⟦n⟧)⟦m⟧ := mk₀ 0 rfl (𝟙 X) ≫ (shiftFunctorAdd' C n m 0 hmn).hom.app X
    have ha : IsIso a := by dsimp only [a, mk₀]; infer_instance
    refine ⟨(shiftFunctor C m).preimage (inv f ≫ a), ?_, ?_⟩
    · have : IsIso ((shiftFunctor C m).map ((shiftFunctor C m).preimage (inv f ≫ a))) := by
        rw [Functor.map_preimage]; infer_instance
      exact isIso_of_reflects_iso _ (shiftFunctor C m)
    · simp [comp, a]
  obtain ⟨g, hg, h⟩ := key f inferInstance hmn
  obtain ⟨f', -, h'⟩ := key g hg hnm
  have hf : f' = f := by
    rw [← mk₀_id_comp 0 rfl f', ← h, comp_assoc f g f' hmn hnm (by omega), h', comp_mk₀_id]
  exact ⟨g, h, hf ▸ h'⟩

end ShiftedHom

/-! ### The ring -/

/-- The direct sum of the groups `X ⟶ X⟦m⟧`, `m : ℤ`. It is a graded ring with the product
`g * f = (f, then g)`. -/
abbrev ShiftedEnd (X : C) : Type v := DirectSum ℤ fun m : ℤ => ShiftedHom X X m

namespace ShiftedEnd

section Ring

omit [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- Two elements of degrees `a = b` are equal if they are equal after a composition with the
identity in degree zero, which changes `a` into `b`. -/
private theorem sigma_eq {X : C} {a b : ℤ} (h : a = b) (x : ShiftedHom X X a)
    (y : ShiftedHom X X b) (hxy : x.comp (ShiftedHom.mk₀ 0 rfl (𝟙 X)) (by simpa using h) = y) :
    (⟨a, x⟩ : GradedMonoid fun m : ℤ => ShiftedHom X X m) = ⟨b, y⟩ := by
  subst h
  rw [← hxy, ShiftedHom.comp_mk₀_id]

noncomputable instance (X : C) : GradedMonoid.GOne (fun m : ℤ => ShiftedHom X X m) :=
  ⟨ShiftedHom.mk₀ 0 rfl (𝟙 X)⟩

noncomputable instance (X : C) : GradedMonoid.GMul (fun m : ℤ => ShiftedHom X X m) :=
  ⟨fun {b a} g f => ShiftedHom.comp f g (rfl : b + a = b + a)⟩

noncomputable instance (X : C) : GradedMonoid.GMonoid (fun m : ℤ => ShiftedHom X X m) where
  one_mul := by
    rintro ⟨a, x⟩
    refine sigma_eq (zero_add a) _ _ ?_
    change (x.comp _ _).comp _ _ = x
    rw [ShiftedHom.comp_assoc _ _ _ (a₁₂ := 0 + a) (a₂₃ := 0) (a := a) rfl rfl (by simp)]
    change x.comp ((ShiftedHom.mk₀ 0 rfl (𝟙 X)).comp (ShiftedHom.mk₀ 0 rfl (𝟙 X)) _) _ = x
    simp
  mul_one := by
    rintro ⟨a, x⟩
    refine sigma_eq (add_zero a) _ _ ?_
    change (ShiftedHom.comp _ x _).comp _ _ = x
    rw [ShiftedHom.comp_assoc _ _ _ (a₁₂ := a + 0) (a₂₃ := a) (a := a) rfl (by simp) (by simp)]
    change (ShiftedHom.mk₀ 0 rfl (𝟙 X)).comp (x.comp (ShiftedHom.mk₀ 0 rfl (𝟙 X)) _) _ = x
    simp
  mul_assoc := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    refine sigma_eq (add_assoc a b c) _ _ ?_
    change (ShiftedHom.comp z (ShiftedHom.comp y x _) _).comp _ _ =
      ShiftedHom.comp (ShiftedHom.comp z y _) x _
    rw [ShiftedHom.comp_assoc z y x (a₁₂ := b + c) (a₂₃ := a + b) (a := a + (b + c)) rfl rfl
      (by ring)]
    rw [ShiftedHom.comp_assoc _ _ _ (a₁₂ := a + b + c) (a₂₃ := a + b) (a := a + (b + c)) rfl
      (by simp) (by ring)]
    rw [ShiftedHom.comp_mk₀_id]

noncomputable instance (X : C) : DirectSum.GRing (fun m : ℤ => ShiftedHom X X m) where
  mul_zero g := ShiftedHom.zero_comp X _ g _
  zero_mul f := ShiftedHom.comp_zero X f _
  mul_add g f f' := ShiftedHom.add_comp (X := X) (Y := X) (Z := X) f f' g _
  add_mul g g' f := ShiftedHom.comp_add (X := X) (Y := X) (Z := X) f g g' _
  natCast n := ShiftedHom.mk₀ 0 rfl (n • 𝟙 X)
  natCast_zero := by simp
  natCast_succ n := by simp [add_smul]; rfl
  intCast n := ShiftedHom.mk₀ 0 rfl (n • 𝟙 X)
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by simp [Int.negSucc_eq, add_smul, ← natCast_zsmul]

end Ring

variable {X : C} {a b c : ℤ}

/-- The element of the ring given by a morphism `X ⟶ X⟦m⟧`. -/
noncomputable def of {m : ℤ} : ShiftedHom X X m →+ ShiftedEnd X :=
  DirectSum.of (fun m : ℤ => ShiftedHom X X m) m

/-- Induction over sums of homogeneous elements. -/
@[elab_as_elim]
theorem induction {P : ShiftedEnd X → Prop} (x : ShiftedEnd X) (zero : P 0)
    (of : ∀ (m : ℤ) (f : ShiftedHom X X m), P (of f)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  DirectSum.induction_on x zero of add

theorem of_injective {m : ℤ} : Function.Injective (of : ShiftedHom X X m → ShiftedEnd X) :=
  DirectSum.of_injective m

/-- The product of the ring: first `f`, then `g`. -/
theorem of_mul_of (g : ShiftedHom X X b) (f : ShiftedHom X X a) (h : b + a = c) :
    of g * of f = of (f.comp g h) := by
  subst h
  exact DirectSum.of_mul_of g f

theorem of_apply_self {m : ℤ} (f : ShiftedHom X X m) : of f m = f :=
  DirectSum.of_eq_same m f

theorem of_apply_of_ne {m n : ℤ} (f : ShiftedHom X X m) (h : m ≠ n) : of f n = 0 :=
  DirectSum.of_eq_of_ne _ _ _ h.symm

theorem of_pow {m : ℤ} (f : ShiftedHom X X m) (k : ℕ) : of f ^ k = of (f.pow k) := by
  induction k with
  | zero =>
    rw [pow_zero, ShiftedHom.pow]
    have h {n : ℤ} (hn : n = 0) : (1 : ShiftedEnd X) = of (ShiftedHom.mk₀ n hn (𝟙 X)) := by
      subst hn; rfl
    exact h _
  | succ k ih => rw [pow_succ', ih]; exact of_mul_of _ _ _

/-- The element of degree zero given by an endomorphism of `X`. -/
noncomputable def ofHom : (X ⟶ X) →+ ShiftedEnd X where
  toFun f := of (ShiftedHom.mk₀ 0 rfl f)
  map_zero' := by rw [ShiftedHom.mk₀_zero, map_zero]
  map_add' f g := by rw [ShiftedHom.mk₀_add, map_add]

theorem ofHom_apply (f : X ⟶ X) : ofHom f = of (ShiftedHom.mk₀ 0 rfl f) := rfl

theorem of_mk₀ {m : ℤ} (hm : m = 0) (f : X ⟶ X) : of (ShiftedHom.mk₀ m hm f) = ofHom f := by
  subst hm; rfl

@[simp] theorem ofHom_id : ofHom (𝟙 X) = 1 := rfl

theorem ofHom_mul_ofHom (g f : X ⟶ X) : ofHom g * ofHom f = ofHom (f ≫ g) := by
  rw [ofHom_apply, ofHom_apply, of_mul_of _ _ (add_zero 0), ShiftedHom.mk₀_comp_mk₀]; rfl

theorem of_mul_ofHom {m : ℤ} (g : ShiftedHom X X m) (f : X ⟶ X) :
    of g * ofHom f = of (f ≫ g : X ⟶ X⟦m⟧) := by
  rw [ofHom_apply, of_mul_of _ _ (add_zero m), ShiftedHom.mk₀_comp]

theorem ofHom_mul_of {m : ℤ} (g : X ⟶ X) (f : ShiftedHom X X m) :
    ofHom g * of f = of (f ≫ g⟦m⟧' : X ⟶ X⟦m⟧) := by
  rw [ofHom_apply, of_mul_of _ _ (zero_add m), ShiftedHom.comp_mk₀]

theorem ofHom_injective : Function.Injective (ofHom : (X ⟶ X) → ShiftedEnd X) :=
  of_injective.comp (ShiftedHom.homEquiv 0 rfl).injective

/-- An element is given by an endomorphism of `X` if and only if its components of the degrees
`m ≠ 0` are zero. -/
theorem exists_ofHom_eq_iff {x : ShiftedEnd X} : (∃ f, ofHom f = x) ↔ ∀ m ≠ 0, x m = 0 := by
  refine ⟨?_, fun h => ⟨(ShiftedHom.homEquiv 0 rfl).symm (x 0), ?_⟩⟩
  · rintro ⟨f, rfl⟩ m hm
    exact of_apply_of_ne _ hm.symm
  · have h1 : ofHom ((ShiftedHom.homEquiv 0 rfl).symm (x 0)) = of (x 0) :=
      congrArg of ((ShiftedHom.homEquiv 0 rfl).apply_symm_apply (x 0))
    rw [h1]
    refine DFinsupp.ext fun m => ?_
    by_cases hm : m = 0
    · subst hm; exact of_apply_self _
    · exact (of_apply_of_ne _ (Ne.symm hm)).trans (h m hm).symm

/-- The endomorphisms of `X` are the part of degree zero: the homomorphism of rings. -/
noncomputable def ofEnd : End X →+* ShiftedEnd X where
  toFun f := ofHom f.asHom
  map_one' := ofHom_id
  map_mul' _ _ := (ofHom_mul_ofHom _ _).symm
  map_zero' := map_zero ofHom
  map_add' _ _ := map_add ofHom _ _

/-! ### Scalars -/

section Linear

variable {R : Type*} [CommRing R] [Linear R C] [∀ n : ℤ, (shiftFunctor C n).Linear R]

omit [∀ n : ℤ, (shiftFunctor C n).Linear R] in
theorem smul_of (r : R) {m : ℤ} (f : ShiftedHom X X m) : r • of f = of (r • f) :=
  ((DirectSum.lof R ℤ (fun m : ℤ => ShiftedHom X X m) m).map_smul r f).symm

omit [∀ n : ℤ, (shiftFunctor C n).Linear R] in
theorem smul_ofHom (r : R) (f : X ⟶ X) : r • ofHom f = ofHom (r • f) := by
  rw [ofHom_apply, smul_of, ofHom_apply, ShiftedHom.mk₀_smul]

private theorem smul_mul (r : R) (x y : ShiftedEnd X) : r • x * y = r • (x * y) := by
  induction x using ShiftedEnd.induction with
  | zero => simp only [smul_zero, zero_mul]
  | add x x' hx hx' => simp only [smul_add, add_mul, hx, hx']
  | of a f =>
    induction y using ShiftedEnd.induction with
    | zero => simp only [smul_zero, mul_zero]
    | add y y' hy hy' => simp only [smul_add, mul_add, hy, hy']
    | of b g => rw [smul_of, of_mul_of _ _ rfl, of_mul_of _ _ rfl, smul_of, ShiftedHom.comp_smul]

omit [∀ n : ℤ, (shiftFunctor C n).Linear R] in
private theorem mul_smul' (r : R) (x y : ShiftedEnd X) : x * r • y = r • (x * y) := by
  induction x using ShiftedEnd.induction with
  | zero => simp only [smul_zero, zero_mul]
  | add x x' hx hx' => simp only [smul_add, add_mul, hx, hx']
  | of a f =>
    induction y using ShiftedEnd.induction with
    | zero => simp only [smul_zero, mul_zero]
    | add y y' hy hy' => simp only [smul_add, mul_add, hy, hy']
    | of b g => rw [smul_of, of_mul_of _ _ rfl, of_mul_of _ _ rfl, smul_of, ShiftedHom.smul_comp]

/-- If `C` is linear over a commutative ring, the shifted endomorphisms are an algebra. -/
noncomputable instance : Algebra R (ShiftedEnd X) := Algebra.ofModule smul_mul mul_smul'

end Linear

/-! ### Multiplication with the powers of a scalar -/

section Scale

variable {R : Type*} [CommRing R] [Linear R C] [∀ n : ℤ, (shiftFunctor C n).Linear R]

/-- The homomorphism that multiplies the elements of degree `m` with `c ^ m`. -/
noncomputable def degreeScale (c : Rˣ) : ShiftedEnd X →+* ShiftedEnd X :=
  DirectSum.toSemiring (fun m => (DistribSMul.toAddMonoidHom _ ((c ^ m : Rˣ) : R)).comp of)
    (by
      change ((c ^ (0 : ℤ) : Rˣ) : R) • (1 : ShiftedEnd X) = 1
      rw [zpow_zero, Units.val_one, one_smul])
    fun {m n} g f => by
      change ((c ^ (m + n) : Rˣ) : R) • of (f.comp g rfl) = _
      rw [← of_mul_of g f rfl]
      change _ = ((c ^ m : Rˣ) : R) • of g * ((c ^ n : Rˣ) : R) • of f
      rw [smul_mul_smul_comm, zpow_add, Units.val_mul]

theorem degreeScale_of (c : Rˣ) {m : ℤ} (f : ShiftedHom X X m) :
    degreeScale c (of f) = ((c ^ m : Rˣ) : R) • of f :=
  DirectSum.toSemiring_of _ _ _ m f

theorem degreeScale_ofHom (c : Rˣ) (f : X ⟶ X) : degreeScale c (ofHom f) = ofHom f := by
  rw [ofHom_apply, degreeScale_of, zpow_zero, Units.val_one, one_smul]

theorem degreeScale_apply (c : Rˣ) (x : ShiftedEnd X) (m : ℤ) :
    degreeScale c x m = ((c ^ m : Rˣ) : R) • x m := by
  induction x using ShiftedEnd.induction with
  | zero => rw [map_zero]; exact (smul_zero _).symm
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, smul_add]
  | of n f =>
    rw [degreeScale_of, smul_of]
    by_cases h : n = m
    · subst h; rw [of_apply_self, of_apply_self]
    · rw [of_apply_of_ne _ h, of_apply_of_ne _ h, smul_zero]

end Scale

/-! ### Functors -/

section Functor

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] (F : C ⥤ D) [F.CommShift ℤ] [F.Additive]

/-- An additive functor that commutes with the shift gives a homomorphism of rings. -/
noncomputable def map : ShiftedEnd X →+* ShiftedEnd (F.obj X) :=
  DirectSum.toSemiring
    (fun m => of.comp ⟨⟨fun f : ShiftedHom X X m => f.map F, ShiftedHom.map_zero F⟩,
      fun f g => ShiftedHom.map_add f g F⟩)
    (by
      change of ((ShiftedHom.mk₀ 0 rfl (𝟙 X)).map F) = 1
      rw [ShiftedHom.map_mk₀, F.map_id]; rfl)
    fun {m n} g f => by
      change of ((f.comp g rfl).map F) = of (g.map F) * of (f.map F)
      rw [of_mul_of _ _ rfl, ShiftedHom.map_comp]

theorem map_of {m : ℤ} (f : ShiftedHom X X m) : map F (of f) = of (f.map F) :=
  DirectSum.toSemiring_of _ _ _ m f

theorem map_ofHom (f : X ⟶ X) : map F (ofHom f) = ofHom (F.map f) := by
  rw [ofHom_apply, map_of, ShiftedHom.map_mk₀, ofHom_apply]

end Functor

/-! ### Isomorphisms -/

/-- The homomorphism of rings of `congr`. -/
private noncomputable def congrHom {Y : C} (e : X ≅ Y) : ShiftedEnd X →+* ShiftedEnd Y :=
  DirectSum.toSemiring
    (fun m => of.comp ⟨⟨fun f : ShiftedHom X X m => (e.inv ≫ f ≫ e.hom⟦m⟧' : Y ⟶ Y⟦m⟧),
      by simp⟩, fun f g => by simp⟩)
    (by
      change of (e.inv ≫ ShiftedHom.mk₀ 0 rfl (𝟙 X) ≫ e.hom⟦(0 : ℤ)⟧' : Y ⟶ Y⟦(0 : ℤ)⟧) = 1
      rw [← ShiftedHom.comp_mk₀ _ 0 rfl, ← ShiftedHom.mk₀_comp 0 rfl]
      simp only [ShiftedHom.mk₀_comp_mk₀, Category.id_comp, e.inv_hom_id]
      rfl)
    fun {m n} g f => by
      change of _ = of _ * of _
      rw [of_mul_of _ _ rfl]
      refine congrArg of ?_
      change e.inv ≫ (f ≫ g⟦n⟧' ≫ _) ≫ _ = (e.inv ≫ f ≫ _) ≫ (e.inv ≫ g ≫ _)⟦n⟧' ≫ _
      have h := (shiftFunctorAdd' C m n (m + n) rfl).inv.naturality e.hom
      simp only [Functor.comp_map] at h
      simp [h]

private theorem congrHom_of {Y : C} (e : X ≅ Y) {m : ℤ} (f : ShiftedHom X X m) :
    congrHom e (of f) = of (e.inv ≫ f ≫ e.hom⟦m⟧' : Y ⟶ Y⟦m⟧) :=
  DirectSum.toSemiring_of _ _ _ m f

private theorem congrHom_symm_apply {Y : C} (e : X ≅ Y) (x : ShiftedEnd X) :
    congrHom e.symm (congrHom e x) = x := by
  induction x using ShiftedEnd.induction with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of m f => rw [congrHom_of, congrHom_of]; exact congrArg of (by simp [← Functor.map_comp])

/-- An isomorphism `e : X ≅ Y` gives an isomorphism of rings; it maps `f : X ⟶ X⟦m⟧` to
`e⁻¹ ≫ f ≫ e⟦m⟧`. -/
noncomputable def congr {Y : C} (e : X ≅ Y) : ShiftedEnd X ≃+* ShiftedEnd Y :=
  .ofRingHom (congrHom e) (congrHom e.symm)
    (RingHom.ext fun x => congrHom_symm_apply e.symm x)
    (RingHom.ext fun x => congrHom_symm_apply e x)

theorem congr_of {Y : C} (e : X ≅ Y) {m : ℤ} (f : ShiftedHom X X m) :
    congr e (of f) = of (e.inv ≫ f ≫ e.hom⟦m⟧' : Y ⟶ Y⟦m⟧) := congrHom_of e f

theorem congr_ofHom {Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    congr e (ofHom f) = ofHom (e.inv ≫ f ≫ e.hom) := by
  rw [ofHom_apply, congr_of, ← ShiftedHom.comp_mk₀ _ 0 rfl, ← ShiftedHom.mk₀_comp 0 rfl]
  simp only [ShiftedHom.mk₀_comp_mk₀]
  rfl

theorem congr_symm {Y : C} (e : X ≅ Y) : (congr e).symm = congr e.symm := rfl

end ShiftedEnd

end CategoryTheory
