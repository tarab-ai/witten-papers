/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.Sl2Weights
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Int.Interval

/-!
# Lefschetz gradings of a ring

Let `A` be a ring with orthogonal idempotents `π i`, `i ∈ ℤ`, `π i = 0` for `|i| > d`, whose sum is
`1`, and with an element `e` of weight two, `e * π i = π (i + 2) * e`, such that `e ^ m` is
invertible from `π (-m)` to `π m`: there is `g m` with `g m * e ^ m = π (-m)`, `e ^ m * g m = π m`.
The model is the ring of endomorphisms of a graded object with an operator `e` as in the hard
Lefschetz theorem. We show that there is an element `f` of weight `-2` such that `e`, `f` and
`h = ∑ i, i • π i` satisfy the relations of `sl₂`. It is given by the formula
`f = ∑ m, m • ∑ i < m, e ^ i * g m * e ^ (m - 1 - i)`, which has no denominators.

## Main definitions

* `LefschetzGrading A`: the data above.
* `LefschetzGrading.HasWeight w a`: `a * π i = π (i + w) * a` for all `i`.
* `LefschetzGrading.wt w a`: the component of weight `w` of `a`.
* `LefschetzGrading.h`, `LefschetzGrading.f`.
* `LefschetzGrading.conj`, `LefschetzGrading.map`, `LefschetzGrading.scale`: the grading conjugated
  by a unit, its image under a homomorphism of rings, and the grading with `c • e` instead of `e`.

## Main results

* `LefschetzGrading.sum_wt`: `a` is the sum of its components.
* `LefschetzGrading.sl2Relations`: the relations of `sl₂`.
* `LefschetzGrading.lowering_unique`: if `A` is a `ℚ`-algebra, `f` is the only element of weight
  `-2` with `[e, f] = h`.
* `LefschetzGrading.g_unique`: the elements `g m` are determined by `π` and `e`.
* `LefschetzGrading.mem_weightSpace_ad`: in a `ℚ`-algebra the elements of weight `w` are the
  eigenvectors of `a ↦ h * a - a * h` for the eigenvalue `w`.
-/

open Finset

/-- Orthogonal idempotents `π i` with `∑ i, π i = 1`, `|i| ≤ d`, and an element `e` of weight two,
such that `e ^ m` is invertible from `π (-m)` to `π m`, with the inverse `g m`. -/
structure LefschetzGrading (A : Type*) [Ring A] where
  /-- The idempotents. -/
  π : ℤ → A
  /-- A bound for the weights. -/
  d : ℕ
  /-- The raising element. -/
  e : A
  /-- The inverse of `e ^ m`, from `π m` to `π (-m)`. -/
  g : ℕ → A
  π_mul_self (i : ℤ) : π i * π i = π i
  π_mul_of_ne {i j : ℤ} (hij : i ≠ j) : π i * π j = 0
  sum_π : ∑ i ∈ Icc (-d : ℤ) d, π i = 1
  e_mul_π (i : ℤ) : e * π i = π (i + 2) * e
  g_mul_pow (m : ℕ) : g m * e ^ m = π (-m)
  pow_mul_g (m : ℕ) : e ^ m * g m = π m
  π_mul_g (m : ℕ) : π (-m) * g m = g m
  g_mul_π (m : ℕ) : g m * π m = g m

namespace LefschetzGrading

variable {A : Type*} [Ring A] (L : LefschetzGrading A)

/-! ### Idempotents and weights -/

theorem π_mul (i j : ℤ) : L.π i * L.π j = if i = j then L.π i else 0 := by
  split_ifs with hij
  · rw [← hij, L.π_mul_self]
  · exact L.π_mul_of_ne hij

theorem π_eq_zero {i : ℤ} (hi : i ∉ Icc (-L.d : ℤ) L.d) : L.π i = 0 := by
  rw [← mul_one (L.π i), ← L.sum_π, mul_sum]
  exact sum_eq_zero fun j hj => L.π_mul_of_ne (by rintro rfl; exact hi hj)

theorem sum_π_of_le {n : ℕ} (hn : L.d ≤ n) : ∑ i ∈ Icc (-n : ℤ) n, L.π i = 1 := by
  rw [← L.sum_π]
  refine (sum_subset (Icc_subset_Icc (by omega) (by omega)) fun i _ hi => L.π_eq_zero hi).symm

/-- `a` maps the part `i` to the part `i + w`, for every `i`. -/
def HasWeight (w : ℤ) (a : A) : Prop := ∀ i, a * L.π i = L.π (i + w) * a

namespace HasWeight

variable {L} {w w' : ℤ} {a b : A}

theorem zero : L.HasWeight w 0 := fun i => by simp

theorem add (ha : L.HasWeight w a) (hb : L.HasWeight w b) : L.HasWeight w (a + b) := fun i => by
  rw [add_mul, mul_add, ha, hb]

theorem neg (ha : L.HasWeight w a) : L.HasWeight w (-a) := fun i => by
  rw [neg_mul, mul_neg, ha]

theorem sub (ha : L.HasWeight w a) (hb : L.HasWeight w b) : L.HasWeight w (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem sum {ι : Type*} {s : Finset ι} {u : ι → A} (hu : ∀ i ∈ s, L.HasWeight w (u i)) :
    L.HasWeight w (∑ i ∈ s, u i) := fun i => by
  rw [sum_mul, mul_sum]; exact sum_congr rfl fun j hj => hu j hj i

theorem smul {R : Type*} [CommSemiring R] [Algebra R A] (ha : L.HasWeight w a) (c : R) :
    L.HasWeight w (c • a) := fun i => by
  rw [smul_mul_assoc, mul_smul_comm, ha]

theorem zsmul (ha : L.HasWeight w a) (n : ℤ) : L.HasWeight w (n • a) := fun i => by
  rw [smul_mul_assoc, mul_smul_comm, ha]

theorem mul (ha : L.HasWeight w a) (hb : L.HasWeight w' b) : L.HasWeight (w + w') (a * b) :=
  fun i => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc, add_assoc, add_comm w']

theorem one : L.HasWeight 0 1 := fun i => by simp

theorem pow (ha : L.HasWeight w a) (n : ℕ) : L.HasWeight (n * w) (a ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ]
    convert ih.mul ha using 1
    push_cast; ring

end HasWeight

theorem hasWeight_e : L.HasWeight 2 L.e := L.e_mul_π

theorem hasWeight_π (j : ℤ) : L.HasWeight 0 (L.π j) := fun i => by
  rw [add_zero, π_mul, π_mul]; split_ifs <;> simp_all

theorem hasWeight_g (m : ℕ) : L.HasWeight (-2 * m) (L.g m) := fun i => by
  rw [← L.π_mul_g, mul_assoc, ← L.g_mul_π, mul_assoc, π_mul, ← mul_assoc (L.π (i + _)), π_mul]
  by_cases hi : (m : ℤ) = i
  · rw [ite_eq_left hi, ite_eq_left (by omega), show i + -2 * m = -m by omega]
  · rw [ite_eq_right hi, ite_eq_right (by omega), mul_zero, mul_zero, zero_mul]

/-- The component of weight `w` of an element. -/
def wt (w : ℤ) : A →+ A where
  toFun a := ∑ i ∈ Icc (-L.d : ℤ) L.d, L.π (i + w) * a * L.π i
  map_zero' := by simp
  map_add' a b := by simp only [mul_add, add_mul, sum_add_distrib]

theorem wt_apply (w : ℤ) (a : A) :
    L.wt w a = ∑ i ∈ Icc (-L.d : ℤ) L.d, L.π (i + w) * a * L.π i := rfl

theorem wt_mul_π (w : ℤ) (a : A) (j : ℤ) : L.wt w a * L.π j = L.π (j + w) * a * L.π j := by
  rw [wt_apply, sum_mul]
  by_cases hj : j ∈ Icc (-L.d : ℤ) L.d
  · rw [sum_eq_single_of_mem j hj fun i _ hi => by rw [mul_assoc, L.π_mul_of_ne hi, mul_zero],
      mul_assoc, L.π_mul_self]
  · rw [L.π_eq_zero hj]; simp

theorem hasWeight_wt (w : ℤ) (a : A) : L.HasWeight w (L.wt w a) := fun j => by
  rw [wt_mul_π, wt_apply, mul_sum]
  by_cases hj : j ∈ Icc (-L.d : ℤ) L.d
  · rw [sum_eq_single_of_mem j hj fun i _ hi => by
      rw [← mul_assoc, ← mul_assoc, L.π_mul_of_ne (by omega), zero_mul, zero_mul],
      ← mul_assoc, ← mul_assoc, L.π_mul_self]
  · rw [L.π_eq_zero hj, mul_zero]
    refine (sum_eq_zero fun i hi => ?_).symm
    rw [← mul_assoc, ← mul_assoc, L.π_mul_of_ne (by rintro h; exact hj (by grind)), zero_mul,
      zero_mul]

/-- An element is determined by its products with the idempotents. -/
theorem ext_mul_π {a b : A} (hab : ∀ i, a * L.π i = b * L.π i) : a = b := by
  rw [← mul_one a, ← mul_one b, ← L.sum_π, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => hab i

theorem HasWeight.wt_eq {L : LefschetzGrading A} {w : ℤ} {a : A} (ha : L.HasWeight w a) :
    L.wt w a = a :=
  L.ext_mul_π fun i => by rw [wt_mul_π, ← ha, mul_assoc, L.π_mul_self]

theorem HasWeight.wt_eq_zero {L : LefschetzGrading A} {w w' : ℤ} {a : A} (ha : L.HasWeight w a)
    (hw : w' ≠ w) : L.wt w' a = 0 :=
  L.ext_mul_π fun i => by
    rw [wt_mul_π, mul_assoc, ha, ← mul_assoc, L.π_mul_of_ne (by omega), zero_mul, zero_mul]

theorem hasWeight_iff {w : ℤ} {a : A} : L.HasWeight w a ↔ L.wt w a = a :=
  ⟨HasWeight.wt_eq, fun h => h ▸ L.hasWeight_wt w a⟩

theorem wt_wt (w w' : ℤ) (a : A) : L.wt w (L.wt w' a) = if w = w' then L.wt w a else 0 := by
  split_ifs with h
  · rw [← h, (L.hasWeight_wt w a).wt_eq]
  · exact (L.hasWeight_wt w' a).wt_eq_zero h

theorem wt_eq_zero {w : ℤ} (hw : (2 * L.d : ℕ) < |w|) (a : A) : L.wt w a = 0 := by
  rw [wt_apply]
  refine sum_eq_zero fun i hi => ?_
  rw [L.π_eq_zero (i := i + w), zero_mul, zero_mul]
  grind

/-- An element is the sum of its components. -/
theorem sum_wt (a : A) : ∑ w ∈ Icc (-(2 * L.d : ℕ) : ℤ) (2 * L.d : ℕ), L.wt w a = a := by
  refine L.ext_mul_π fun i => ?_
  by_cases hi : i ∈ Icc (-L.d : ℤ) L.d
  · rw [sum_mul]
    simp only [wt_mul_π]
    rw [← sum_mul, ← sum_mul]
    congr 1
    conv_rhs => rw [← one_mul a, ← L.sum_π]
    congr 1
    symm
    refine sum_bij_ne_zero (fun j _ _ => j - i) (fun j hj _ => by grind) (by intros; omega)
      (fun w hw h0 => ⟨i + w, ?_, h0, by ring⟩) (fun j _ _ => by congr 1; ring)
    by_contra h
    exact h0 (L.π_eq_zero h)
  · rw [L.π_eq_zero hi, mul_zero, mul_zero]

/-- An element is zero if all its components are zero. -/
theorem eq_zero_of_wt {a : A} (ha : ∀ w, L.wt w a = 0) : a = 0 := by
  rw [← L.sum_wt a]; exact sum_eq_zero fun w _ => ha w

/-- Two elements are equal if all their components are equal. -/
theorem ext_wt {a b : A} (hab : ∀ w, L.wt w a = L.wt w b) : a = b :=
  sub_eq_zero.1 <| L.eq_zero_of_wt fun w => by rw [map_sub, hab, sub_self]

/-- The component of a product with an element that has a weight. -/
theorem wt_mul_right {w' : ℤ} {b : A} (hb : L.HasWeight w' b) (w : ℤ) (a : A) :
    L.wt w (a * b) = L.wt (w - w') a * b := by
  refine L.ext_mul_π fun i => ?_
  rw [wt_mul_π, mul_assoc, mul_assoc, mul_assoc, hb, ← mul_assoc (L.wt _ _), wt_mul_π,
    show i + w' + (w - w') = i + w by ring]
  simp only [mul_assoc]

theorem wt_mul_left {w' : ℤ} {a : A} (ha : L.HasWeight w' a) (w : ℤ) (b : A) :
    L.wt w (a * b) = a * L.wt (w - w') b := by
  refine L.ext_mul_π fun i => ?_
  rw [wt_mul_π, mul_assoc a, wt_mul_π, mul_assoc (L.π (i + (w - w'))), ← mul_assoc a, ha,
    show i + (w - w') + w' = i + w by ring]
  simp only [mul_assoc]

/-! ### The lowering element -/

/-- The element which is `i` on the part `i`. -/
def h : A := ∑ i ∈ Icc (-L.d : ℤ) L.d, i • L.π i

/-- The lowering element. -/
def f : A := ∑ m ∈ range (L.d + 1), (m : ℤ) • ∑ i ∈ range m, L.e ^ i * L.g m * L.e ^ (m - 1 - i)

theorem h_mul_π (i : ℤ) : L.h * L.π i = i • L.π i := by
  rw [h, sum_mul]
  by_cases hi : i ∈ Icc (-L.d : ℤ) L.d
  · rw [sum_eq_single_of_mem i hi fun j _ hj => by rw [smul_mul_assoc, L.π_mul_of_ne hj, smul_zero],
      smul_mul_assoc, L.π_mul_self]
  · rw [L.π_eq_zero hi]; simp

theorem π_mul_h (i : ℤ) : L.π i * L.h = i • L.π i := by
  rw [h, mul_sum]
  by_cases hi : i ∈ Icc (-L.d : ℤ) L.d
  · rw [sum_eq_single_of_mem i hi fun j _ hj => by
      rw [mul_smul_comm, L.π_mul_of_ne hj.symm, smul_zero], mul_smul_comm, L.π_mul_self]
  · rw [L.π_eq_zero hi]; simp

theorem hasWeight_h : L.HasWeight 0 L.h := fun i => by rw [add_zero, h_mul_π, π_mul_h]

/-- The commutator of `h` with an element of weight `w`. -/
theorem HasWeight.h_mul_sub {L : LefschetzGrading A} {w : ℤ} {a : A} (ha : L.HasWeight w a) :
    L.h * a - a * L.h = w • a :=
  L.ext_mul_π fun i => by
    rw [sub_mul, mul_assoc, ha, ← mul_assoc, h_mul_π, mul_assoc, h_mul_π, smul_mul_assoc,
      mul_smul_comm, ha, ← sub_smul, smul_mul_assoc, ha, add_sub_cancel_left]

theorem hasWeight_f : L.HasWeight (-2) L.f := by
  refine HasWeight.sum fun m _ => (HasWeight.sum fun i hi => ?_).zsmul _
  convert ((L.hasWeight_e.pow i).mul (L.hasWeight_g m)).mul (L.hasWeight_e.pow (m - 1 - i)) using 1
  have := mem_range.1 hi
  push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + i ≤ m by omega)]
  ring

private theorem telescope (e g : A) (m : ℕ) :
    e * (∑ i ∈ range m, e ^ i * g * e ^ (m - 1 - i)) -
      (∑ i ∈ range m, e ^ i * g * e ^ (m - 1 - i)) * e = e ^ m * g - g * e ^ m := by
  rw [mul_sum, sum_mul]
  have h1 : ∀ i ∈ range m,
      e * (e ^ i * g * e ^ (m - 1 - i)) = e ^ (i + 1) * g * e ^ (m - (i + 1)) := by
    intro i _
    rw [show m - (i + 1) = m - 1 - i by omega, pow_succ']
    simp only [mul_assoc]
  have h2 : ∀ i ∈ range m, e ^ i * g * e ^ (m - 1 - i) * e = e ^ i * g * e ^ (m - i) := by
    intro i hi
    have : m - i = (m - 1 - i) + 1 := by have := mem_range.1 hi; omega
    rw [this, pow_succ]
    simp only [mul_assoc]
  rw [sum_congr rfl h1, sum_congr rfl h2, ← sum_sub_distrib,
    sum_range_sub (fun i => e ^ i * g * e ^ (m - i)) m]
  simp

private theorem sum_smul_sub (u : ℤ → A) (n : ℕ) :
    ∑ m ∈ range (n + 1), (m : ℤ) • (u m - u (-m)) = ∑ i ∈ Icc (-n : ℤ) n, i • u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ) =
        insert (-(n + 1 : ℕ) : ℤ) (insert ((n + 1 : ℕ) : ℤ) (Icc (-n : ℤ) n)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [sum_range_succ, ih, h1, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
    module

theorem e_mul_f_sub : L.e * L.f - L.f * L.e = L.h := by
  rw [f, mul_sum, sum_mul, ← sum_sub_distrib, h, ← sum_smul_sub]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, telescope, L.pow_mul_g, L.g_mul_pow]

/-- The elements `h`, `e`, `f` satisfy the relations of `sl₂`. -/
theorem sl2Relations : Sl2Relations L.h L.e L.f where
  e_mul_f := L.e_mul_f_sub
  h_mul_e := by rw [L.hasWeight_e.h_mul_sub, ← natCast_zsmul]; rfl
  h_mul_f := by rw [L.hasWeight_f.h_mul_sub, neg_smul, ← natCast_zsmul]; rfl

/-! ### Uniqueness of the data -/

/-- The elements `g m` are determined by the idempotents and `e`. -/
theorem g_unique {L L' : LefschetzGrading A} (hπ : L.π = L'.π) (he : L.e = L'.e) (m : ℕ) :
    L.g m = L'.g m := by
  rw [← L.g_mul_π, hπ, ← L'.pow_mul_g, ← he, ← mul_assoc, L.g_mul_pow, hπ, L'.π_mul_g]

/-- The components of an element are determined by the idempotents. -/
theorem wt_congr {L L' : LefschetzGrading A} (hπ : L.π = L'.π) : L.wt = L'.wt := by
  ext w a
  exact L.ext_mul_π fun i => by rw [wt_mul_π, hπ, wt_mul_π]

theorem g_eq_zero {m : ℕ} (hm : L.d < m) : L.g m = 0 := by
  rw [← L.g_mul_π, L.π_eq_zero (by simp only [mem_Icc]; omega), mul_zero]

theorem f_eq_sum {n : ℕ} (hn : L.d ≤ n) : L.f =
    ∑ m ∈ range (n + 1), (m : ℤ) • ∑ i ∈ range m, L.e ^ i * L.g m * L.e ^ (m - 1 - i) := by
  refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm => ?_
  rw [L.g_eq_zero (by simpa using hm)]
  simp

/-- The lowering element is determined by the idempotents and `e`. -/
theorem f_congr {L L' : LefschetzGrading A} (hπ : L.π = L'.π) (he : L.e = L'.e) : L.f = L'.f := by
  rw [L.f_eq_sum (le_max_left L.d L'.d), L'.f_eq_sum (le_max_right L.d L'.d), he]
  simp only [g_unique hπ he]

/-! ### Change of the grading -/

section Change

variable {B : Type*} [Ring B]

/-- The image of a Lefschetz grading under a homomorphism of rings. -/
@[simps]
def map (φ : A →+* B) : LefschetzGrading B where
  π i := φ (L.π i)
  d := L.d
  e := φ L.e
  g m := φ (L.g m)
  π_mul_self i := by rw [← map_mul, L.π_mul_self]
  π_mul_of_ne hij := by rw [← map_mul, L.π_mul_of_ne hij, map_zero]
  sum_π := by rw [← map_sum, L.sum_π, map_one]
  e_mul_π i := by rw [← map_mul, L.e_mul_π, map_mul]
  g_mul_pow m := by rw [← map_pow, ← map_mul, L.g_mul_pow]
  pow_mul_g m := by rw [← map_pow, ← map_mul, L.pow_mul_g]
  π_mul_g m := by rw [← map_mul, L.π_mul_g]
  g_mul_π m := by rw [← map_mul, L.g_mul_π]

theorem wt_map (φ : A →+* B) (w : ℤ) (a : A) : (L.map φ).wt w (φ a) = φ (L.wt w a) := by
  simp [wt_apply, map_sum, map_mul]

/-- Conjugation with a unit, `x ↦ u * x * u⁻¹`. -/
@[simps]
def conjHom (u : Aˣ) : A →+* A where
  toFun x := u * x * ↑u⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [mul_add, add_mul]

/-- The Lefschetz grading conjugated by a unit. -/
def conj (u : Aˣ) : LefschetzGrading A := L.map (conjHom u)

/-- The Lefschetz grading with `c • e` instead of `e`, for a unit `c` of the coefficients. -/
@[simps]
def scale {R : Type*} [CommRing R] [Algebra R A] (c : Rˣ) : LefschetzGrading A where
  π := L.π
  d := L.d
  e := (c : R) • L.e
  g m := ((c⁻¹ : Rˣ) : R) ^ m • L.g m
  π_mul_self := L.π_mul_self
  π_mul_of_ne := L.π_mul_of_ne
  sum_π := L.sum_π
  e_mul_π i := by rw [smul_mul_assoc, L.e_mul_π, mul_smul_comm]
  g_mul_pow m := by
    rw [smul_pow, smul_mul_smul_comm, ← mul_pow, Units.inv_mul, one_pow, one_smul, L.g_mul_pow]
  pow_mul_g m := by
    rw [smul_pow, smul_mul_smul_comm, ← mul_pow, Units.mul_inv, one_pow, one_smul, L.pow_mul_g]
  π_mul_g m := by rw [mul_smul_comm, L.π_mul_g]
  g_mul_π m := by rw [smul_mul_assoc, L.g_mul_π]

theorem wt_scale {R : Type*} [CommRing R] [Algebra R A] (c : Rˣ) : (L.scale c).wt = L.wt :=
  wt_congr rfl

end Change

/-! ### The action by commutators -/

section Ad

variable {B : Type*} [Ring B] [Algebra ℚ B]

/-- The commutator with an element of a `ℚ`-algebra, `ad a x = a * x - x * a`, as an endomorphism of
the `ℚ`-module. It is defined for every `ℚ`-algebra; a Lefschetz grading does not occur. -/
def ad : B →ₗ[ℚ] Module.End ℚ B := LinearMap.mul ℚ B - (LinearMap.mul ℚ B).flip

theorem ad_apply (a x : B) : ad a x = a * x - x * a := rfl

theorem ad_mul_ad_sub (a b : B) : ad a * ad b - ad b * ad a = ad (a * b - b * a) := by
  ext x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, ad_apply]
  noncomm_ring

/-- The commutators with the elements of an `sl₂`-triple satisfy the relations of `sl₂`. -/
theorem _root_.Sl2Relations.ad {h e f : B} (H : Sl2Relations h e f) :
    Sl2Relations (ad h) (ad e) (ad f) where
  e_mul_f := by rw [ad_mul_ad_sub, H.e_mul_f]
  h_mul_e := by rw [ad_mul_ad_sub, H.h_mul_e, map_nsmul]
  h_mul_f := by rw [ad_mul_ad_sub, H.h_mul_f, map_neg, map_nsmul]

variable (L : LefschetzGrading B)

/-- The elements of weight `w` are the eigenvectors of the commutator with `h`. -/
theorem mem_weightSpace_ad {w : ℤ} {a : B} :
    a ∈ Sl2Relations.weightSpace (ad L.h) w ↔ L.HasWeight w a := by
  rw [Sl2Relations.mem_weightSpace, ad_apply, Int.cast_smul_eq_zsmul]
  refine ⟨fun ha => ?_, fun ha => ha.h_mul_sub⟩
  rw [hasWeight_iff]
  refine L.ext_wt fun w' => ?_
  rw [wt_wt]
  split_ifs with hw
  · rfl
  · have h1 : w' • L.wt w' a = w • L.wt w' a := by
      rw [← (L.hasWeight_wt w' a).h_mul_sub, ← map_zsmul, ← ha, map_sub,
        L.wt_mul_left L.hasWeight_h, L.wt_mul_right L.hasWeight_h, sub_zero]
    have h2 : ((w' - w : ℤ) : ℚ) • L.wt w' a = 0 := by
      rw [Int.cast_smul_eq_zsmul, sub_smul, h1, sub_self]
    exact ((smul_eq_zero.1 h2).resolve_left (Int.cast_ne_zero.2 (sub_ne_zero.2 hw))).symm

theorem boundedWeights_ad : Sl2Relations.BoundedWeights (ad L.h) (2 * L.d) := fun w hw => by
  rw [eq_bot_iff]
  intro a ha
  rw [mem_weightSpace_ad] at ha
  rw [Submodule.mem_bot, ← ha.wt_eq, L.wt_eq_zero hw]

/-- In a `ℚ`-algebra `f` is the only element of weight `-2` with `[e, f] = h`. -/
theorem lowering_unique {x : B} (hx : L.HasWeight (-2) x) (hex : L.e * x - x * L.e = L.h) :
    x = L.f := by
  have h1 := L.sl2Relations.ad.eq_zero_of_weight_neg L.boundedWeights_ad (w := -2) (by norm_num)
    (L.mem_weightSpace_ad.2 (hx.sub L.hasWeight_f))
  refine sub_eq_zero.1 (h1 ?_)
  have h2 : ad L.e (x - L.f) = 0 := by
    rw [map_sub, ad_apply, ad_apply, hex, L.e_mul_f_sub, sub_self]
  rw [h2, map_zero]

end Ad

/-! ### Example: matrices of size two -/

section Example

/-- The Lefschetz grading of the `2 × 2` matrices with the weights `-1, 1`, over any ring. -/
def matrixTwo (R : Type*) [Ring R] : LefschetzGrading (Matrix (Fin 2) (Fin 2) R) where
  π i := if i = -1 then !![1, 0; 0, 0] else if i = 1 then !![0, 0; 0, 1] else 0
  d := 1
  e := !![0, 0; 1, 0]
  g m := if m = 1 then !![0, 1; 0, 0] else 0
  π_mul_self i := by
    split_ifs <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
  π_mul_of_ne {i j} hij := by
    split_ifs <;> first | omega | (ext a b; fin_cases a <;> fin_cases b <;> simp)
  sum_π := by
    have : Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
    rw [this]
    simp [Matrix.one_fin_two]
  e_mul_π i := by
    split_ifs <;> first | omega | (ext a b; fin_cases a <;> fin_cases b <;> simp)
  g_mul_pow m := by
    by_cases hm : m = 1
    · subst hm; ext a b; fin_cases a <;> fin_cases b <;> simp
    · have h1 : ¬(-(m : ℤ)) = -1 := by omega
      have h2 : ¬(-(m : ℤ)) = 1 := by omega
      simp only [ite_eq_right hm, ite_eq_right h1, ite_eq_right h2, zero_mul]
  pow_mul_g m := by
    by_cases hm : m = 1
    · subst hm; ext a b; fin_cases a <;> fin_cases b <;> simp
    · have h1 : ¬(m : ℤ) = -1 := by omega
      have h2 : ¬(m : ℤ) = 1 := by omega
      simp only [ite_eq_right hm, ite_eq_right h1, ite_eq_right h2, mul_zero]
  π_mul_g m := by
    by_cases hm : m = 1
    · subst hm; ext a b; fin_cases a <;> fin_cases b <;> simp
    · have h1 : ¬(-(m : ℤ)) = -1 := by omega
      have h2 : ¬(-(m : ℤ)) = 1 := by omega
      simp only [ite_eq_right hm, ite_eq_right h1, ite_eq_right h2, mul_zero]
  g_mul_π m := by
    by_cases hm : m = 1
    · subst hm; ext a b; fin_cases a <;> fin_cases b <;> simp
    · have h1 : ¬(m : ℤ) = -1 := by omega
      have h2 : ¬(m : ℤ) = 1 := by omega
      simp only [ite_eq_right hm, ite_eq_right h1, ite_eq_right h2, mul_zero]

/-- For the `2 × 2` matrices the formula gives the usual lowering element. -/
theorem f_matrixTwo (R : Type*) [Ring R] : (matrixTwo R).f = !![0, 1; 0, 0] := by
  simp [f, matrixTwo]

theorem h_matrixTwo (R : Type*) [Ring R] : (matrixTwo R).h = !![-1, 0; 0, 1] := by
  have : Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [h, show (matrixTwo R).d = 1 from rfl, this]
  simp [matrixTwo]

/-- The matrix `!![0, 1; 0, 0]` is the only one of weight `-2` whose commutator with
`!![0, 0; 1, 0]` is `!![-1, 0; 0, 1]`. -/
example {x : Matrix (Fin 2) (Fin 2) ℚ} (hx : (matrixTwo ℚ).HasWeight (-2) x)
    (hex : !![0, 0; 1, 0] * x - x * !![0, 0; 1, 0] = !![-1, 0; 0, 1]) : x = !![0, 1; 0, 0] := by
  rw [← h_matrixTwo] at hex
  rw [← f_matrixTwo, (matrixTwo ℚ).lowering_unique hx hex]

/-- The elements of weight `w` of a `ℚ`-algebra with a Lefschetz grading are the direct sum of the
commutators of `e` with the elements of weight `w - 2` and of the elements of weight `w` that
commute with `f`. For the `2 × 2` matrices and `w = 0` these are the multiples of `!![-1, 0; 0, 1]`
and of the unit matrix. -/
example (w : ℤ) :
    let V := Sl2Relations.weightSpace (ad (matrixTwo ℚ).h)
    Disjoint ((V (w - 2)).map (ad (matrixTwo ℚ).e)) (LinearMap.ker (ad (matrixTwo ℚ).f) ⊓ V w) ∧
      (V (w - 2)).map (ad (matrixTwo ℚ).e) ⊔ (LinearMap.ker (ad (matrixTwo ℚ).f) ⊓ V w) = V w :=
  (matrixTwo ℚ).sl2Relations.ad.disjoint_and_sup_eq_weightSpace (matrixTwo ℚ).boundedWeights_ad w

end Example

end LefschetzGrading
