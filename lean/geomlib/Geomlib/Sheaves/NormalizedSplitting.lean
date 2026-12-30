/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.NormalForm
import Geomlib.Sheaves.Deligne

/-!
# The canonical splitting of Deligne

Let `X` be a bounded object of a `ℚ`-linear triangulated category with a t-structure, and let
`η : X ⟶ X⟦2⟧` satisfy the hypothesis of the relative hard Lefschetz theorem, see
`Geomlib.Sheaves.Deligne`. Then `X` has splittings `X ≅ ⨁ n, H^n(X)`, in general more than one. For
each of them `η` has components `η_i`, `i ≥ 0`, that consist of morphisms
`H^n(X) ⟶ H^{n + 2 - i}(X)⟦2⟧`. We show that exactly one splitting has the property that
`(ad η_0) ^ (i - 1)` kills `η_i` for all `i ≥ 1`. It is the third of the three splittings in
Deligne's paper of 1994, in the numbering of de Cataldo, section 2.6.

An equivalent condition: `η - η_0` commutes with the lowering element of the `sl₂`-triple that is
given by `η_0`.

The proof reduces the statement to `LefschetzGrading.existsUnique_isNormal`, for the ring of shifted
endomorphisms of `X`: another splitting changes the idempotents, hence the Lefschetz grading, by
conjugation with a unit `1 + ν`, where `ν` is an endomorphism of `X` that lowers the degree.

## Main definitions

* `LefschetzGrading.ofElement`: the Lefschetz grading of a ring that is given by idempotents and an
  element with components of weights at most `2`.
* `CategoryTheory.Triangulated.TStructure.DegreeDecomposition.component η i`: the component `η_i`.
* `CategoryTheory.Triangulated.TStructure.Splitting.IsNormalized`,
  `CategoryTheory.Triangulated.TStructure.DegreeDecomposition.IsNormalized`: the condition of
  Deligne on a splitting and on a decomposition into objects in one degree.

## Main results

* `CategoryTheory.Triangulated.TStructure.IsLefschetz.existsUnique_isNormalized`: there is exactly
  one normalized splitting.
* `CategoryTheory.Triangulated.TStructure.DegreeDecomposition.isNormalized_iff_commute`: the
  condition in terms of the lowering element.
* `CategoryTheory.Triangulated.TStructure.DegreeDecomposition.IsNormalized.π_comp_ι_eq`: the
  projections of `X` to the summands of a normalized decomposition depend only on `η`.
* `CategoryTheory.Triangulated.TStructure.DegreeDecomposition.isNormalized_units_smul_iff`,
  `CategoryTheory.Triangulated.TStructure.DegreeDecomposition.IsNormalized.ofIso`,
  `CategoryTheory.Triangulated.TStructure.DegreeDecomposition.IsNormalized.map`: the canonical
  splitting is compatible with multiples of `η`, with isomorphisms, and with functors that shift the
  degrees by a constant.
* `CategoryTheory.Triangulated.TStructure.Splitting.IsNormalized.eq_map`: such a functor maps the
  canonical splitting to the canonical splitting.

Examples are in `Geomlib.Sheaves.NormalizedSplittingExamples`.

## References

* P. Deligne, *Décompositions dans la catégorie dérivée*, in: Motives (Seattle 1991),
  Proc. Symp. Pure Math. 55, part 1, 1994
* M. A. de Cataldo, *Hodge-theoretic splitting mechanisms for projective maps*, arXiv:1312.1169
-/

open CategoryTheory Limits Pretriangulated Triangulated Finset

universe v v' u u'

/-! ### A Lefschetz grading from idempotents and one element -/

namespace LefschetzGrading

section OfElement

variable {A : Type*} [Ring A] {π : ℤ → A} {d : ℕ} {η : A} {g : ℕ → A}
  (hself : ∀ i, π i * π i = π i) (hne : ∀ i j, i ≠ j → π i * π j = 0)
  (hsum : ∑ i ∈ Icc (-d : ℤ) d, π i = 1) (hη : ∀ i j, j + 2 < i → π i * η * π j = 0)
  (hg : ∀ m : ℕ, π (-m) * g m = g m) (hg' : ∀ m : ℕ, g m * π m = g m)
  (h₁ : ∀ m : ℕ, π m * η ^ m * π (-m) * g m = π m)
  (h₂ : ∀ m : ℕ, g m * (π m * η ^ m * π (-m)) = π (-m))

include hne hsum in
private theorem π_eq_zero_aux {i : ℤ} (hi : i ∉ Icc (-d : ℤ) d) : π i = 0 := by
  rw [← one_mul (π i), ← hsum, sum_mul]
  exact sum_eq_zero fun j hj => hne _ _ (by rintro rfl; exact hi hj)

include hself hne hsum in
private theorem sum_mul_π_aux (w j : ℤ) :
    (∑ i ∈ Icc (-d : ℤ) d, π (i + w) * η * π i) * π j = π (j + w) * η * π j := by
  rw [sum_mul]
  by_cases hj : j ∈ Icc (-d : ℤ) d
  · rw [sum_eq_single_of_mem j hj fun i _ hi => by rw [mul_assoc, hne _ _ hi, mul_zero],
      mul_assoc, hself]
  · rw [π_eq_zero_aux hne hsum hj]; simp

include hself hne hsum in
private theorem π_mul_sum_aux (w j : ℤ) :
    π (j + w) * (∑ i ∈ Icc (-d : ℤ) d, π (i + w) * η * π i) = π (j + w) * η * π j := by
  rw [mul_sum]
  by_cases hj : j ∈ Icc (-d : ℤ) d
  · rw [sum_eq_single_of_mem j hj fun i _ hi => by
      rw [← mul_assoc, ← mul_assoc, hne _ _ (by simpa using hi.symm), zero_mul, zero_mul],
      ← mul_assoc, ← mul_assoc, hself]
  · rw [π_eq_zero_aux hne hsum hj, mul_zero]
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_assoc, ← mul_assoc, hne _ _ (by rintro h; exact hj (by simp at h; exact h ▸ hi)),
      zero_mul, zero_mul]

include hne hsum hη in
private theorem π_mul_pow_mul_π_aux (k : ℕ) (i j : ℤ) (h : j + 2 * k < i) :
    π i * η ^ k * π j = 0 := by
  induction k generalizing i with
  | zero => rw [pow_zero, mul_one, hne _ _ (by rintro rfl; simp at h)]
  | succ k ih =>
    rw [pow_succ', ← mul_one (π i * _), mul_assoc, one_mul, ← mul_assoc, ← mul_one (π i * η),
      ← hsum, mul_sum, sum_mul, sum_mul]
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : l + 2 < i
    · rw [hη _ _ hl, zero_mul, zero_mul]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (π l), ih l (by push_cast at h; lia), mul_zero]

include hself hne hsum hη in
private theorem pow_mul_π_aux (k : ℕ) (j : ℤ) :
    (∑ i ∈ Icc (-d : ℤ) d, π (i + 2) * η * π i) ^ k * π j = π (j + 2 * k) * η ^ k * π j := by
  set e := ∑ i ∈ Icc (-d : ℤ) d, π (i + 2) * η * π i with he
  induction k with
  | zero => simp [hself]
  | succ k ih =>
    have h1 : π (j + 2 * (k + 1 : ℕ)) * η ^ (k + 1) * π j =
        ∑ l ∈ Icc (-d : ℤ) d, π (j + 2 * (k + 1 : ℕ)) * η * π l * (η ^ k * π j) := by
      rw [← sum_mul, ← mul_sum, hsum, mul_one, pow_succ']
      simp only [mul_assoc]
    have h2 : π (j + 2 * k) * η ^ k * π j = π (j + 2 * k) * (π (j + 2 * k) * η ^ k * π j) := by
      rw [← mul_assoc, ← mul_assoc, hself]
    rw [pow_succ', mul_assoc, ih, h2, ← mul_assoc, he, sum_mul_π_aux hself hne hsum, h1]
    have h3 : j + 2 * (k : ℤ) + 2 = j + 2 * (k + 1 : ℕ) := by push_cast; ring
    rw [h3]
    by_cases hl : j + 2 * (k : ℤ) ∈ Icc (-d : ℤ) d
    · rw [sum_eq_single_of_mem _ hl fun l _ hl' => ?_]
      · simp only [mul_assoc]
        rw [← mul_assoc (π (j + 2 * (k : ℤ))) (π (j + 2 * (k : ℤ))), hself]
      · rcases lt_or_gt_of_ne hl' with hl' | hl'
        · rw [hη _ _ (by push_cast; lia), zero_mul]
        · rw [mul_assoc, ← mul_assoc (π l), π_mul_pow_mul_π_aux hne hsum hη k l j hl', mul_zero]
    · rw [π_eq_zero_aux hne hsum hl, zero_mul, zero_mul, mul_zero]
      refine (sum_eq_zero fun l hl'' => ?_).symm
      have hl' : l ≠ j + 2 * (k : ℤ) := by rintro rfl; exact hl hl''
      rcases lt_or_gt_of_ne hl' with hl' | hl'
      · rw [hη _ _ (by push_cast; lia), zero_mul]
      · rw [mul_assoc, ← mul_assoc (π l), π_mul_pow_mul_π_aux hne hsum hη k l j hl', mul_zero]

include hself hne hsum in
private theorem pow_mul_π_comm_aux (k : ℕ) (j : ℤ) :
    (∑ i ∈ Icc (-d : ℤ) d, π (i + 2) * η * π i) ^ k * π j =
      π (j + 2 * k) * (∑ i ∈ Icc (-d : ℤ) d, π (i + 2) * η * π i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, sum_mul_π_aux hself hne hsum,
      ← π_mul_sum_aux hself hne hsum, mul_assoc]
    congr 2
    push_cast; ring

/-- Let `η` be an element of a ring with orthogonal idempotents `π i`, `∑ i, π i = 1`, such that all
its components have weights at most `2`, and let `g m` be an inverse of the component
`π m * η ^ m * π (-m)`. Then the component of weight `2` of `η` is the raising element of a
Lefschetz grading. -/
def ofElement : LefschetzGrading A where
  π := π
  d := d
  e := ∑ i ∈ Icc (-d : ℤ) d, π (i + 2) * η * π i
  g := g
  π_mul_self := hself
  π_mul_of_ne h := hne _ _ h
  sum_π := hsum
  e_mul_π i := by rw [sum_mul_π_aux hself hne hsum, π_mul_sum_aux hself hne hsum]
  g_mul_pow m := by
    have h := pow_mul_π_aux hself hne hsum hη m (-m)
    have h' := pow_mul_π_comm_aux hself hne hsum (η := η) m (-m)
    rw [show -(m : ℤ) + 2 * m = m by ring] at h h'
    rw [← hg', mul_assoc, ← h', h, h₂]
  pow_mul_g m := by
    have h := pow_mul_π_aux hself hne hsum hη m (-m)
    rw [← hg, ← mul_assoc, h, show -(m : ℤ) + 2 * m = m by ring, h₁]
  π_mul_g := hg
  g_mul_π := hg'

theorem isPerturbation_ofElement :
    (ofElement hself hne hsum hη hg hg' h₁ h₂).IsPerturbation η :=
  ⟨wt_apply _ _ _, fun w hw => (wt_apply _ _ _).trans
    (sum_eq_zero fun i _ => hη _ _ (by lia))⟩

end OfElement

end LefschetzGrading

/-! ### The idempotents of a decomposition -/

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

omit [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
private theorem ShiftedHom.sandwich_comp {X Y A B B' : C} {m n : ℤ} (hnm : n + m = 0) (p : X ⟶ A)
    (φ : ShiftedHom A B m) (j : B ⟶ Y) (p' : Y ⟶ B) (ψ : ShiftedHom B A n) (j' : A ⟶ B')
    (hj : j ≫ p' = 𝟙 B) (h : φ.comp ψ hnm = ShiftedHom.mk₀ 0 rfl (𝟙 A)) :
    ShiftedHom.comp (X := X) (Y := Y) (Z := B') (p ≫ φ ≫ j⟦m⟧') (p' ≫ ψ ≫ j'⟦n⟧') hnm =
      ShiftedHom.mk₀ 0 rfl (p ≫ j') := by
  have h1 := (shiftFunctorAdd' C n m 0 hnm).inv.naturality j'
  simp only [Functor.comp_map] at h1
  have h2 : j⟦m⟧' ≫ p'⟦m⟧' = 𝟙 _ := by rw [← Functor.map_comp, hj, Functor.map_id]
  have h3 : φ ≫ ψ⟦m⟧' ≫ (shiftFunctorAdd' C n m 0 hnm).inv.app A = ShiftedHom.mk₀ 0 rfl (𝟙 A) := h
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc, h1]
  rw [reassoc_of% h2, reassoc_of% h3]
  simp [ShiftedHom.mk₀, ← NatTrans.naturality]

namespace Triangulated.TStructure

variable [HasZeroObject C] [Pretriangulated C] {t : TStructure C} {X : C}

open ShiftedEnd

namespace DegreeDecomposition

variable (D : t.DegreeDecomposition X)

/-- The projection of `X` to the summand in degree `n`, as an element of the ring of shifted
endomorphisms. -/
noncomputable def idem (n : ℤ) : ShiftedEnd X := ofHom (D.π n ≫ D.ι n)

theorem idem_mul_self (n : ℤ) : D.idem n * D.idem n = D.idem n := by
  rw [idem, ofHom_mul_ofHom, Category.assoc, ← Category.assoc (D.ι n), D.ι_π, Category.id_comp]

theorem idem_mul_of_ne {n m : ℤ} (h : n ≠ m) : D.idem n * D.idem m = 0 := by
  rw [idem, idem, ofHom_mul_ofHom, Category.assoc, ← Category.assoc (D.ι m), D.ι_π_of_ne h.symm,
    zero_comp, comp_zero, map_zero]

theorem idem_eq_zero {n : ℤ} (h : n ∉ D.support) : D.idem n = 0 := by
  rw [idem, D.π_eq_zero h, zero_comp, map_zero]

theorem sum_idem {S : Finset ℤ} (hS : D.support ⊆ S) : ∑ n ∈ S, D.idem n = 1 := by
  rw [← sum_subset hS fun n _ h => D.idem_eq_zero h]
  simp only [idem]
  rw [← map_sum, D.sum_π_ι, ofHom_id]

/-- The product `idem b * f * idem a` is the component of `f : X ⟶ X⟦m⟧` from degree `a` to
degree `b`. -/
theorem idem_mul_of_mul_idem {m : ℤ} (f : ShiftedHom X X m) (a b : ℤ) :
    D.idem b * of f * D.idem a =
      of (D.π a ≫ (D.ι a ≫ f ≫ (D.π b)⟦m⟧') ≫ (D.ι b)⟦m⟧' : X ⟶ X⟦m⟧) := by
  rw [idem, idem, ofHom_mul_of, of_mul_ofHom, Functor.map_comp]
  simp only [Category.assoc]

/-- A morphism `X ⟶ X⟦m⟧` has no component from degree `n` to degree `n'` if `n' > n + m`. -/
theorem idem_mul_of_mul_idem_eq_zero {m n n' : ℤ} (f : ShiftedHom X X m) (h : n + m < n') :
    D.idem n' * of f * D.idem n = 0 := by
  have h1 : t.IsGE ((D.obj n')⟦m⟧) (n' - m) := t.isGE_shift _ n' m _ (by ring)
  have h2 : D.ι n ≫ f ≫ (D.π n')⟦m⟧' = 0 := t.zero _ n (n' - m)
  rw [D.idem_mul_of_mul_idem, h2, zero_comp, comp_zero, map_zero]

theorem idem_mul_ofHom_mul_idem (V : X ⟶ X) (n n' : ℤ) :
    D.idem n' * ofHom V * D.idem n = ofHom (D.π n ≫ (D.ι n ≫ V ≫ D.π n') ≫ D.ι n') := by
  rw [idem, idem, ofHom_mul_ofHom, ofHom_mul_ofHom]
  simp only [Category.assoc]

/-- If the component of `f : X ⟶ X⟦m⟧` from degree `a` to degree `b` is an isomorphism, it has an
inverse in the ring of shifted endomorphisms. -/
theorem exists_inverse {m a b : ℤ} (f : ShiftedHom X X m)
    (hf : IsIso (D.ι a ≫ f ≫ (D.π b)⟦m⟧')) : ∃ g : ShiftedEnd X, D.idem a * g = g ∧
      g * D.idem b = g ∧ D.idem b * of f * D.idem a * g = D.idem b ∧
      g * (D.idem b * of f * D.idem a) = D.idem a := by
  let φ : ShiftedHom (D.obj a) (D.obj b) m := D.ι a ≫ f ≫ (D.π b)⟦m⟧'
  have : IsIso φ := hf
  obtain ⟨ψ, h1, h2⟩ := ShiftedHom.exists_comp_eq_mk₀ φ (neg_add_cancel m) (add_neg_cancel m)
  have h3 : D.idem b * of f * D.idem a = of (D.π a ≫ φ ≫ (D.ι b)⟦m⟧' : X ⟶ X⟦m⟧) :=
    D.idem_mul_of_mul_idem f a b
  refine ⟨of (D.π b ≫ ψ ≫ (D.ι a)⟦-m⟧' : X ⟶ X⟦-m⟧), ?_, ?_, ?_, ?_⟩
  · rw [idem, ofHom_mul_of]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [← Category.assoc (D.ι a), D.ι_π, Category.id_comp]
  · rw [idem, of_mul_ofHom, Category.assoc, ← Category.assoc (D.ι b), D.ι_π, Category.id_comp]
  · rw [h3, of_mul_of _ _ (add_neg_cancel m),
      ShiftedHom.sandwich_comp (add_neg_cancel m) _ ψ _ _ φ _ (D.ι_π a) h2]
    rfl
  · rw [h3, of_mul_of _ _ (neg_add_cancel m),
      ShiftedHom.sandwich_comp (neg_add_cancel m) _ φ _ _ ψ _ (D.ι_π b) h1]
    rfl

/-! ### Normalized decompositions -/

/-- The component `η_i` of a morphism `η : X ⟶ X⟦2⟧` for a decomposition `X = ⨁ n, obj n`: the sum
of the components `obj n ⟶ (obj (n + 2 - i))⟦2⟧`. If the summands are written as shifts of objects
in degree `0`, these are elements of `Ext ^ i`. -/
noncomputable def component (η : ShiftedHom X X (2 : ℤ)) (i : ℤ) : ShiftedEnd X :=
  ∑ n ∈ D.support, D.idem (n + 2 - i) * of η * D.idem n

theorem component_eq_sum (η : ShiftedHom X X (2 : ℤ)) (i : ℤ) {S : Finset ℤ}
    (hS : D.support ⊆ S) : D.component η i = ∑ n ∈ S, D.idem (n + 2 - i) * of η * D.idem n :=
  sum_subset hS fun n _ h => by rw [D.idem_eq_zero h, mul_zero]

/-- The components `η_i`, `i < 0`, are zero. -/
theorem component_eq_zero (η : ShiftedHom X X (2 : ℤ)) {i : ℤ} (hi : i < 0) :
    D.component η i = 0 :=
  sum_eq_zero fun n _ => D.idem_mul_of_mul_idem_eq_zero η (by lia)

variable [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ]

/-- The condition of Deligne on a decomposition `X = ⨁ n, obj n` and a morphism `η : X ⟶ X⟦2⟧`:
`(ad η_0) ^ (i - 1)` kills the component `η_i`, for all `i ≥ 1`. In particular `η_1 = 0`. -/
def IsNormalized (η : ShiftedHom X X (2 : ℤ)) : Prop :=
  ∀ i : ℕ, 1 ≤ i → (LefschetzGrading.ad (D.component η 0) ^ (i - 1)) (D.component η i) = 0

section Grading

variable [IsTriangulated C] {η : ShiftedHom X X (2 : ℤ)} {c : ℤ}

/-- A number `d` such that all summands that are not zero have degrees in `c - d, …, c + d`. -/
def radius (c : ℤ) : ℕ := D.support.sup fun n => (n - c).natAbs

omit [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] [IsTriangulated C] in
theorem support_subset (c : ℤ) :
    D.support ⊆ (Icc (-D.radius c : ℤ) (D.radius c)).map (addLeftEmbedding c) := fun n hn => by
  have h : (n - c).natAbs ≤ D.radius c := le_sup (f := fun n => (n - c).natAbs) hn
  exact mem_map.2 ⟨n - c, by rw [mem_Icc]; lia, by simp⟩

omit [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] in
private theorem exists_inverse_pow (hη : t.IsLefschetz η c) (m : ℕ) : ∃ g : ShiftedEnd X,
    D.idem (c + -m) * g = g ∧ g * D.idem (c + m) = g ∧
      D.idem (c + m) * of η ^ m * D.idem (c + -m) * g = D.idem (c + m) ∧
      g * (D.idem (c + m) * of η ^ m * D.idem (c + -m)) = D.idem (c + -m) := by
  rw [of_pow, ← sub_eq_add_neg]
  exact D.exists_inverse _ ((D.isLefschetz_iff η c).1 hη m)

/-- The Lefschetz grading of the ring of shifted endomorphisms: the idempotents are the projections
to the summands, the summand of degree `n` has the weight `n - c`, and the raising element is the
component `η_0`. -/
noncomputable def lefschetzGrading (hη : t.IsLefschetz η c) : LefschetzGrading (ShiftedEnd X) :=
  .ofElement (π := fun i => D.idem (c + i)) (d := D.radius c) (η := of η)
    (g := fun m => (D.exists_inverse_pow hη m).choose)
    (fun _ => D.idem_mul_self _) (fun _ _ h => D.idem_mul_of_ne fun h' => h (by lia))
    (by
      rw [← D.sum_idem (D.support_subset c), sum_map]; rfl)
    (fun i j h => D.idem_mul_of_mul_idem_eq_zero η (by lia))
    (fun m => (D.exists_inverse_pow hη m).choose_spec.1)
    (fun m => (D.exists_inverse_pow hη m).choose_spec.2.1)
    (fun m => (D.exists_inverse_pow hη m).choose_spec.2.2.1)
    (fun m => (D.exists_inverse_pow hη m).choose_spec.2.2.2)

omit [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] in
@[simp] theorem lefschetzGrading_π (hη : t.IsLefschetz η c) (i : ℤ) :
    (D.lefschetzGrading hη).π i = D.idem (c + i) := rfl

omit [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] in
theorem isPerturbation_of (hη : t.IsLefschetz η c) :
    (D.lefschetzGrading hη).IsPerturbation (of η) := LefschetzGrading.isPerturbation_ofElement ..

omit [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] in
theorem wt_of (hη : t.IsLefschetz η c) (w : ℤ) :
    (D.lefschetzGrading hη).wt w (of η) = D.component η (2 - w) := by
  rw [D.component_eq_sum η _ (D.support_subset c), sum_map, LefschetzGrading.wt_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [lefschetzGrading_π, lefschetzGrading_π, addLeftEmbedding_apply]
  congr 3
  ring

omit [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] in
theorem lefschetzGrading_e (hη : t.IsLefschetz η c) :
    (D.lefschetzGrading hη).e = D.component η 0 := by
  rw [← (D.isPerturbation_of hη).1, wt_of, sub_self]

/-- The condition of Deligne is the condition on the normal form in the ring of shifted
endomorphisms. -/
theorem isNormalized_iff (hη : t.IsLefschetz η c) :
    D.IsNormalized η ↔ (D.lefschetzGrading hη).IsNormal (of η) := by
  have h (a : ℕ) : (2 : ℤ) - (1 - a) = (a + 1 : ℕ) := by push_cast; ring
  refine ⟨fun H a => ?_, fun H i hi => ?_⟩
  · rw [lefschetzGrading_e, wt_of, h]
    exact H (a + 1) (by lia)
  · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by lia⟩
    have := H a
    rwa [lefschetzGrading_e, wt_of, h] at this

/-- The condition of Deligne in terms of the lowering element `f` of the `sl₂`-triple that is given
by `η_0`: all components `η_i`, `i ≥ 1`, commute with `f`; equivalently, `η - η_0` commutes with
`f`. -/
theorem isNormalized_iff_commute (hη : t.IsLefschetz η c) : D.IsNormalized η ↔
    Commute (D.lefschetzGrading hη).f (of η - D.component η 0) := by
  rw [D.isNormalized_iff hη, LefschetzGrading.isNormal_iff_commute (D.isPerturbation_of hη),
    lefschetzGrading_e]

end Grading

end DegreeDecomposition

/-! ### The canonical splitting -/

section Main

variable [IsTriangulated C] [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ]
  {η : ShiftedHom X X (2 : ℤ)} {c : ℤ}

namespace Splitting

/-- A splitting `X ≅ ⨁ n, H^n(X)` is **normalized** for `η : X ⟶ X⟦2⟧` if the components `η_i` of
`η`, where `η_i` consists of morphisms `H^n(X) ⟶ H^{n + 2 - i}(X)⟦2⟧`, satisfy the condition of
Deligne: `(ad η_0) ^ (i - 1)` kills `η_i` for all `i ≥ 1`. If `η` satisfies the hypothesis of the
relative hard Lefschetz theorem, this means that `η - η_0` commutes with the lowering element of the
`sl₂`-triple given by `η_0`, see `DegreeDecomposition.isNormalized_iff_commute`. -/
def IsNormalized (s : t.Splitting X) (hX : t.bounded X) (η : ShiftedHom X X (2 : ℤ)) : Prop :=
  (s.decomposition hX).IsNormalized η

variable (s₀ s : t.Splitting X) (hX : t.bounded X)

/-- The endomorphism of `X` that maps the summands of `s₀` to those of `s`. -/
private noncomputable def change : X ⟶ X :=
  ∑ n ∈ (s₀.decomposition hX).support, s₀.proj hX n ≫ s.ι n

omit [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] in
private theorem ι_change (n : ℤ) : s₀.ι n ≫ change s₀ s hX = s.ι n := by
  rw [change, Preadditive.comp_sum]
  by_cases hn : n ∈ (s₀.decomposition hX).support
  · rw [sum_eq_single_of_mem n hn fun m _ hm => by
      rw [← Category.assoc, s₀.ι_proj_of_ne hX hm.symm, zero_comp],
      ← Category.assoc, s₀.ι_proj, Category.id_comp]
  · have h2 : s₀.ι n = 0 := (s₀.decomposition hX).ι_eq_zero hn
    have h3 : s.ι n = s₀.ι n ≫ s₀.proj hX n ≫ s.ι n := by
      rw [← Category.assoc, s₀.ι_proj, Category.id_comp]
    rw [h3, h2, zero_comp]
    exact sum_eq_zero fun _ _ => zero_comp

omit [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] in
/-- If `U` maps the summands of `s₀` to those of `s`, then `U - 1` lowers the degree. -/
private theorem weightsLE_of_ι (hη : t.IsLefschetz η c) (U : X ⟶ X)
    (hU : ∀ n, s₀.ι n ≫ U = s.ι n) :
    ((s₀.decomposition hX).lefschetzGrading hη).WeightsLE (-1) (ofHom U - 1) := fun w hw => by
  rw [LefschetzGrading.wt_apply]
  refine sum_eq_zero fun i _ => ?_
  have h1 : s₀.ι (c + i) ≫ (U - 𝟙 X) ≫ s₀.proj hX (c + (i + w)) = 0 := by
    rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id, hU]
    exact comp_eq_zero_of_mem_homLE (s₀.ι_sub_ι_mem s (sub_add_cancel (c + i) 1)) _
      (show c + i - 1 < c + (i + w) by lia)
  rw [← ofHom_id, ← map_sub, DegreeDecomposition.lefschetzGrading_π,
    DegreeDecomposition.lefschetzGrading_π, DegreeDecomposition.idem_mul_ofHom_mul_idem]
  exact (congrArg (fun f => ofHom (s₀.proj hX (c + i) ≫ f ≫ s₀.ι (c + (i + w)))) h1).trans
    (by simp)

/-- If the unit `u = 1 + ν`, where `ν` lowers the degree, maps the summands of `s₀` to those of `s`,
then `s` is normalized for `η` if and only if `u⁻¹ η u` is normal for the grading given by `s₀`. -/
private theorem isNormalized_iff_of_ι (hη : t.IsLefschetz η c) (u : (ShiftedEnd X)ˣ) (U : X ⟶ X)
    (hu : (u : ShiftedEnd X) = ofHom U) (hU : ∀ n, s₀.ι n ≫ U = s.ι n) :
    s.IsNormalized hX η ↔
      ((s₀.decomposition hX).lefschetzGrading hη).IsNormal (↑u⁻¹ * of η * u) := by
  set D₀ := s₀.decomposition hX with hD₀
  set D := s.decomposition hX with hD
  have hw := weightsLE_of_ι s₀ s hX hη U hU
  rw [← hu] at hw
  -- the idempotents of `s` are conjugate to those of `s₀`
  have h1 (n : ℤ) : U ≫ s.proj hX n = s₀.proj hX n := by
    have h2 (m : ℤ) : ((s₀.proj hX m ≫ s₀.ι m) ≫ U) ≫ s.proj hX n =
        s₀.proj hX m ≫ s.ι m ≫ s.proj hX n := by
      rw [Category.assoc (s₀.proj hX m), hU, Category.assoc]
    rw [← Category.id_comp U, ← s₀.sum_proj_ι hX, Preadditive.sum_comp, Preadditive.sum_comp]
    simp only [h2]
    by_cases hn : n ∈ D₀.support
    · rw [sum_eq_single_of_mem n hn fun m _ hm => by rw [s.ι_proj_of_ne hX hm, comp_zero],
        s.ι_proj, Category.comp_id]
    · have h3 : s₀.proj hX n = 0 := D₀.π_eq_zero hn
      rw [h3]
      exact sum_eq_zero fun m hm => by
        rw [s.ι_proj_of_ne hX (by rintro rfl; exact hn hm), comp_zero]
  have h2 (n : ℤ) : D.idem n * u = u * D₀.idem n := by
    have h3 : D.idem n = ofHom (s.proj hX n ≫ s.ι n) := rfl
    have h4 : D₀.idem n = ofHom (s₀.proj hX n ≫ s₀.ι n) := rfl
    rw [hu, h3, h4, ofHom_mul_ofHom, ofHom_mul_ofHom, ← Category.assoc, h1, Category.assoc, hU]
  have hπ : (D.lefschetzGrading hη).π = ((D₀.lefschetzGrading hη).conj u).π := funext fun i => by
    change D.idem (c + i) = u * D₀.idem (c + i) * ↑u⁻¹
    rw [← h2, Units.mul_inv_cancel_right]
  have h4 : (u : ShiftedEnd X) * (↑u⁻¹ * of η * u) * ↑u⁻¹ = of η := by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
  have he : (D.lefschetzGrading hη).e = ((D₀.lefschetzGrading hη).conj u).e := by
    have h5 := ((D₀.isPerturbation_of hη).conj hw).map (LefschetzGrading.conjHom u)
    have h6 : LefschetzGrading.conjHom u (↑u⁻¹ * of η * u) = of η := h4
    rw [h6] at h5
    rw [← (D.isPerturbation_of hη).1, LefschetzGrading.wt_congr hπ]
    exact h5.1
  rw [IsNormalized, D.isNormalized_iff hη, LefschetzGrading.isNormal_congr hπ he,
    ← (D₀.lefschetzGrading hη).isNormal_conj_iff u, h4]

end Splitting

/-- **The canonical splitting (Deligne): exactly one splitting is normalized.** Let `X` be a bounded
object of a `ℚ`-linear triangulated category with a t-structure, and let `η : X ⟶ X⟦2⟧` satisfy the
hypothesis of the relative hard Lefschetz theorem. Then there is exactly one splitting
`X ≅ ⨁ n, H^n(X)` for which `η` is normalized. -/
theorem IsLefschetz.existsUnique_isNormalized (hX : t.bounded X) (hη : t.IsLefschetz η c) :
    ∃! s : t.Splitting X, s.IsNormalized hX η := by
  obtain ⟨s₀⟩ := hη.nonempty_splitting hX
  set L := (s₀.decomposition hX).lefschetzGrading hη with hL
  have hpert : L.IsPerturbation (of η) := (s₀.decomposition hX).isPerturbation_of hη
  have hex := LefschetzGrading.existsUnique_isNormal hpert
  refine existsUnique_of_exists_of_unique ?_ fun s s' hs hs' => ?_
  · obtain ⟨u, ⟨hu, hn⟩, -⟩ := hex
    -- the unit has degree zero
    have hφ := LefschetzGrading.map_eq_of_isNormal (R := ℚ) hpert hu hn
      (degreeScale (R := ℚ) (Units.mk0 2 two_ne_zero)) (fun i => degreeScale_ofHom _ _)
      (Units.mk0 2 two_ne_zero ^ (2 : ℤ)) (degreeScale_of _ _)
    obtain ⟨U, hU⟩ := (exists_ofHom_eq_iff (x := (u : ShiftedEnd X))).2 fun m hm => by
      have h : degreeScale (R := ℚ) (Units.mk0 2 two_ne_zero) (u : ShiftedEnd X) m =
        (u : ShiftedEnd X) m := congrArg (fun x : ShiftedEnd X => x m) hφ
      rw [degreeScale_apply, ← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℚ, ← add_smul] at h
      refine (smul_eq_zero.1 h).resolve_left fun h2 => hm ?_
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← sub_eq_add_neg, sub_eq_zero] at h2
      exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h2
    -- so it defines another splitting
    have hmem (n : ℤ) : s₀.ι n ≫ U - s₀.ι n ∈ t.homLE (n - 1) _ X := by
      refine ((s₀.decomposition hX).mem_homLE_iff _).2 fun m hm => ?_
      have h1 : L.wt (m - n) (u - 1 : ShiftedEnd X) * L.π (n - c) = 0 := by
        rw [hu _ (by lia), zero_mul]
      rw [LefschetzGrading.wt_mul_π, ← hU, ← ofHom_id, ← map_sub, hL,
        DegreeDecomposition.lefschetzGrading_π, DegreeDecomposition.lefschetzGrading_π,
        DegreeDecomposition.idem_mul_ofHom_mul_idem, show c + (n - c + (m - n)) = m by ring,
        show c + (n - c) = n by ring] at h1
      have h2 : s₀.proj hX n ≫ (s₀.ι n ≫ (U - 𝟙 X) ≫ s₀.proj hX m) ≫ s₀.ι m = 0 :=
        ofHom_injective (h1.trans (map_zero _).symm)
      have h3 := congrArg (fun f => s₀.ι n ≫ f ≫ s₀.proj hX m) h2
      simp only [Category.assoc, zero_comp, comp_zero, s₀.ι_proj, Category.comp_id] at h3
      rw [← Category.assoc (s₀.ι n) (s₀.proj hX n), s₀.ι_proj, Category.id_comp, ← Category.assoc,
        Preadditive.comp_sub, Category.comp_id] at h3
      exact h3
    refine ⟨s₀.ofSubMem _ hmem, ?_⟩
    exact (Splitting.isNormalized_iff_of_ι s₀ _ hX hη u U hU.symm fun n => by simp).2 hn
  · -- two normalized splittings differ by a unit, which is one
    have h1 (s : t.Splitting X) (hs : s.IsNormalized hX η) : ∃ u : (ShiftedEnd X)ˣ,
        (u : ShiftedEnd X) = ofHom (Splitting.change s₀ s hX) ∧
          L.WeightsLE (-1) (u - 1 : ShiftedEnd X) ∧ L.IsNormal (↑u⁻¹ * of η * u) := by
      have h2 := Splitting.weightsLE_of_ι s₀ s hX hη _ (Splitting.ι_change s₀ s hX)
      obtain ⟨u, hu⟩ := h2.isUnit_one_add
      rw [add_sub_cancel] at hu
      exact ⟨u, hu, hu ▸ h2, (Splitting.isNormalized_iff_of_ι s₀ s hX hη u _ hu
        (Splitting.ι_change s₀ s hX)).1 hs⟩
    obtain ⟨u, h2, h3⟩ := h1 s hs
    obtain ⟨u', h2', h3'⟩ := h1 s' hs'
    obtain rfl := hex.unique h3 h3'
    have h4 := ofHom_injective (h2.symm.trans h2')
    exact Splitting.ext_ι fun n => by
      rw [← Splitting.ι_change s₀ s hX, h4, Splitting.ι_change]

end Main

/-! ### Functoriality -/

section Functoriality

variable [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] {η : ShiftedHom X X (2 : ℤ)} {c : ℤ}

namespace DegreeDecomposition

variable {D D' : t.DegreeDecomposition X}

omit [Linear ℚ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℚ] in
theorem component_congr (h : ∀ n, D.idem n = D'.idem n) (η : ShiftedHom X X (2 : ℤ)) (i : ℤ) :
    D.component η i = D'.component η i := by
  rw [D.component_eq_sum η i (S := D.support ∪ D'.support) subset_union_left,
    D'.component_eq_sum η i (S := D.support ∪ D'.support) subset_union_right]
  simp only [h]

/-- The condition of Deligne depends only on the idempotents of the decomposition. -/
theorem isNormalized_congr (h : ∀ n, D.idem n = D'.idem n) :
    D.IsNormalized η ↔ D'.IsNormalized η := by
  simp only [IsNormalized, component_congr h]

/-- A decomposition is normalized if and only if the splitting that it defines is normalized. -/
theorem isNormalized_toSplitting_iff [IsTriangulated C] (hX : t.bounded X) :
    D.toSplitting.IsNormalized hX η ↔ D.IsNormalized η :=
  isNormalized_congr fun n => congrArg ofHom (D.toSplitting_π_comp_ι hX n)

/-- **Uniqueness, for decompositions.** Two decompositions of `X` into objects in one degree that
are normalized for `η` have the same projections `X ⟶ X` to the summands. -/
theorem IsNormalized.π_comp_ι_eq [IsTriangulated C] (hη : t.IsLefschetz η c)
    (hD : D.IsNormalized η) (hD' : D'.IsNormalized η) (n : ℤ) :
    D.π n ≫ D.ι n = D'.π n ≫ D'.ι n := by
  have h := (hη.existsUnique_isNormalized D.bounded).unique
    ((isNormalized_toSplitting_iff D.bounded).2 hD) ((isNormalized_toSplitting_iff D.bounded).2 hD')
  rw [← D.toSplitting_π_comp_ι D.bounded, ← D'.toSplitting_π_comp_ι D.bounded, h]

/-- **Functoriality, scalars.** A decomposition is normalized for `η` if and only if it is
normalized for `a • η`, where `a` is a unit. -/
theorem isNormalized_units_smul_iff {R : Type*} [CommRing R] [Linear R C]
    [∀ n : ℤ, (shiftFunctor C n).Linear R] (a : Rˣ) :
    D.IsNormalized ((a : R) • η) ↔ D.IsNormalized η := by
  have h (b : Rˣ) (θ : ShiftedHom X X (2 : ℤ)) (hθ : D.IsNormalized θ) :
      D.IsNormalized ((b : R) • θ) := fun i hi => by
    have h1 (j : ℤ) : D.component ((b : R) • θ) j = (b : R) • D.component θ j := by
      simp only [component, ← smul_of, smul_sum, mul_smul_comm, smul_mul_assoc]
    have h2 (n : ℕ) (x : ShiftedEnd X) : (LefschetzGrading.ad (D.component θ 0) ^ n) ((b : R) • x) =
        (b : R) • (LefschetzGrading.ad (D.component θ 0) ^ n) x := by
      induction n generalizing x with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ← ih, LefschetzGrading.ad_apply,
          LefschetzGrading.ad_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rw [h1, h1, LefschetzGrading.ad_smul_pow, h2, hθ i hi, smul_zero, smul_zero]
  refine ⟨fun H => ?_, h a η⟩
  simpa [smul_smul] using h a⁻¹ _ H

/-- **Functoriality, isomorphisms.** An isomorphism `e : X ≅ X'` carries a decomposition that is
normalized for `η` to one that is normalized for `e⁻¹ ≫ η ≫ e⟦2⟧`. -/
theorem IsNormalized.ofIso (hD : D.IsNormalized η) {X' : C} (e : X ≅ X') :
    (D.ofIso e).IsNormalized (e.inv ≫ η ≫ e.hom⟦(2 : ℤ)⟧' : X' ⟶ X'⟦(2 : ℤ)⟧) := by
  have h1 (n : ℤ) : (D.ofIso e).idem n = congr e (D.idem n) := by
    have h : (e.inv ≫ D.π n) ≫ D.ι n ≫ e.hom = e.inv ≫ (D.π n ≫ D.ι n) ≫ e.hom := by
      simp only [Category.assoc]
    rw [idem, idem, congr_ofHom]
    exact congrArg ofHom h
  have h2 (i : ℤ) : (D.ofIso e).component (e.inv ≫ η ≫ e.hom⟦(2 : ℤ)⟧' : X' ⟶ X'⟦(2 : ℤ)⟧) i =
      congr e (D.component η i) := by
    simp only [component, map_sum, map_mul, h1, congr_of]
    rfl
  intro i hi
  have h3 := LefschetzGrading.map_ad_pow (congr e : ShiftedEnd X →+* ShiftedEnd X')
    (D.component η 0) (D.component η i) (i - 1)
  rw [h2, h2]
  exact h3.symm.trans (by rw [hD i hi]; exact map_zero _)

section Map

variable {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasZeroObject C'] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C'] [Linear ℚ C']
  [∀ n : ℤ, (shiftFunctor C' n).Linear ℚ] {t' : TStructure C'}

/-- **Functoriality, functors.** Let `G` be an additive functor that commutes with the shift and
maps the summand `obj n`, in degree `n`, to an object in degree `n + r`, for all `n`. Then `G`
carries a decomposition that is normalized for `η` to one that is normalized for `G(η)`. -/
theorem IsNormalized.mapOfObj (hD : D.IsNormalized η) (G : C ⥤ C') [G.Additive] [G.CommShift ℤ]
    (r : ℤ) (hLE : ∀ n, t'.IsLE (G.obj (D.obj n)) (n + r))
    (hGE : ∀ n, t'.IsGE (G.obj (D.obj n)) (n + r)) :
    (D.mapOfObj G r hLE hGE).IsNormalized (η.map G) := by
  have h1 (n : ℤ) : (D.mapOfObj G r hLE hGE).idem n = ShiftedEnd.map G (D.idem (n - r)) := by
    rw [idem, idem, map_ofHom, G.map_comp]
    rfl
  have h2 (i : ℤ) : (D.mapOfObj G r hLE hGE).component (η.map G) i =
      ShiftedEnd.map G (D.component η i) := by
    simp only [component, map_sum, map_mul, h1, ← map_of]
    simp only [mapOfObj_support, sum_map, addRightEmbedding_apply]
    refine sum_congr rfl fun n _ => ?_
    rw [show n + r + 2 - i - r = n + 2 - i by ring, add_sub_cancel_right]
  intro i hi
  rw [h2, h2, ← LefschetzGrading.map_ad_pow, hD i hi, map_zero]

/-- **Functoriality, functors.** Let `G` be an additive functor that commutes with the shift and
maps objects in degree `n` to objects in degree `n + r`. Then `G` carries a decomposition that is
normalized for `η` to one that is normalized for `G(η)`. For splittings see
`Splitting.IsNormalized.map`. -/
theorem IsNormalized.map (hD : D.IsNormalized η) (G : C ⥤ C') [G.Additive] [G.CommShift ℤ] (r : ℤ)
    (hLE : ∀ Y n, t.IsLE Y n → t'.IsLE (G.obj Y) (n + r))
    (hGE : ∀ Y n, t.IsGE Y n → t'.IsGE (G.obj Y) (n + r)) :
    (D.map G r hLE hGE).IsNormalized (η.map G) :=
  hD.mapOfObj G r (fun n => hLE _ n (D.isLE n)) fun n => hGE _ n (D.isGE n)

end Map

end DegreeDecomposition

namespace Splitting

variable [IsTriangulated C] {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasZeroObject C']
  [HasShift C' ℤ] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C'] [IsTriangulated C']
  [Linear ℚ C'] [∀ n : ℤ, (shiftFunctor C' n).Linear ℚ] {t' : TStructure C'} {s : t.Splitting X}
  {hX : t.bounded X} (hs : s.IsNormalized hX η) (G : C ⥤ C') [G.Additive] [G.CommShift ℤ] (r : ℤ)
  (hLE : ∀ Y n, t.IsLE Y n → t'.IsLE (G.obj Y) (n + r))
  (hGE : ∀ Y n, t.IsGE Y n → t'.IsGE (G.obj Y) (n + r)) (hX' : t'.bounded (G.obj X))

include hs

/-- **Functoriality, functors, for splittings.** Let `G` be an additive functor that commutes with
the shift and maps objects in degree `n` to objects in degree `n + r`. If a splitting of `X` is
normalized for `η`, then the splitting of `G(X)` that `G` makes of it is normalized for `G(η)`. -/
theorem IsNormalized.map :
    ((s.decomposition hX).map G r hLE hGE).toSplitting.IsNormalized hX' (η.map G) :=
  (DegreeDecomposition.isNormalized_toSplitting_iff hX').2
    (DegreeDecomposition.IsNormalized.map hs G r hLE hGE)

/-- **The canonical splitting is mapped to the canonical splitting.** If `η` satisfies the
hypothesis of the relative hard Lefschetz theorem, then the image of the normalized splitting of `X`
under `G` is the only splitting of `G(X)` that is normalized for `G(η)`. -/
theorem IsNormalized.eq_map (hη : t.IsLefschetz η c) {s' : t'.Splitting (G.obj X)}
    (hs' : s'.IsNormalized hX' (η.map G)) :
    s' = ((s.decomposition hX).map G r hLE hGE).toSplitting :=
  ((hη.map hX G r hLE hGE).existsUnique_isNormalized hX').unique hs' (hs.map G r hLE hGE hX')

end Splitting

end Functoriality

end Triangulated.TStructure

end CategoryTheory
