/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Square roots of invertible matrices

Over an algebraically closed field of characteristic different from 2, every invertible matrix `A`
has a square root which is a polynomial in `A`. So the root commutes with everything that commutes
with `A`, and it is symmetric if `A` is. The proof interpolates the square roots of the eigenvalues
and lifts the result with Newton's method from the reduced algebra to `K[X] / (charpoly A)`.

## Main statements

* `Matrix.exists_aeval_mul_self_eq`: the square root.
* `Matrix.transpose_aeval`: the transpose of a polynomial in `A` is the polynomial in `Aᵀ`.
* `Polynomial.exists_dvd_pow_of_forall_eval`: a polynomial that vanishes at the roots of `m` has a
  power divisible by `m`.
-/

open Polynomial

variable {K : Type*} [Field K]

/-- Over an algebraically closed field, a polynomial that vanishes at all roots of the monic
polynomial `m` has a power which is divisible by `m`. -/
theorem Polynomial.exists_dvd_pow_of_forall_eval [IsAlgClosed K] {m h : K[X]} (hm : m.Monic)
    (hr : ∀ z, m.eval z = 0 → h.eval z = 0) : ∃ k, m ∣ h ^ k := by
  have h1 : ∀ s : Multiset K, (∀ z ∈ s, h.eval z = 0) →
      (s.map fun z => X - C z).prod ∣ h ^ Multiset.card s := fun s => by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact mul_dvd_mul (dvd_iff_isRoot.mpr (hs a (Multiset.mem_cons_self a s)))
        (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))
  refine ⟨Multiset.card m.roots, ?_⟩
  have h2 := h1 m.roots fun z hz => hr z ((mem_roots hm.ne_zero).mp hz)
  rwa [← (IsAlgClosed.splits m).eq_prod_roots_of_monic hm] at h2

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The transpose of a polynomial in a matrix. -/
theorem transpose_aeval {R : Type*} [CommRing R] (A : Matrix n n R) (q : R[X]) :
    (aeval A q)ᵀ = aeval Aᵀ q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, transpose_add, hp, hq]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, transpose_smul,
      transpose_pow]

/-- An invertible matrix over an algebraically closed field of characteristic `≠ 2` has a square
root that is a polynomial in the matrix. -/
theorem exists_aeval_mul_self_eq [IsAlgClosed K] [NeZero (2 : K)] {A : Matrix n n K}
    (hA : A.det ≠ 0) : ∃ q : K[X], aeval A q * aeval A q = A := by
  let m := A.charpoly
  have hm : m.Monic := A.charpoly_monic
  have hm0 : m.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    intro h0
    refine hA ?_
    rw [Matrix.det_eq_sign_charpoly_coeff]
    exact mul_eq_zero_of_right _ h0
  choose r hr using fun z : K => IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
  classical
  let q := Lagrange.interpolate m.roots.toFinset id r
  have hq : ∀ z, m.eval z = 0 → (q ^ 2 - X).eval z = 0 := fun z hz => by
    have h1 : q.eval z = r z := Lagrange.eval_interpolate_at_node (v := id) r
      Function.injective_id.injOn (Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr hz))
    rw [eval_sub, eval_pow, h1, eval_X, hr, sub_self]
  obtain ⟨k, hk⟩ := exists_dvd_pow_of_forall_eval hm hq
  let I := Ideal.span {m}
  let π := Ideal.Quotient.mk I
  have hπ : ∀ f, π f = 0 ↔ m ∣ f := fun f =>
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let P : (K[X] ⧸ I)[X] := X ^ 2 - C (π X)
  have hP : ∀ x : K[X] ⧸ I, aeval x P = x ^ 2 - π X := fun x => by simp [P]
  have hnil : IsNilpotent (aeval (π q) P) := ⟨k, by
    rw [hP, ← map_pow, ← map_sub, ← map_pow]; exact (hπ _).mpr hk⟩
  have hX : IsUnit (π X) := by
    have h1 : π X * π (divX m) = - π (C (m.eval 0)) := by
      rw [eq_neg_iff_add_eq_zero, ← map_mul, ← map_add, ← coeff_zero_eq_eval_zero, mul_comm,
        divX_mul_X_add]
      exact (hπ m).mpr dvd_rfl
    have h2 : IsUnit (- π (C (m.eval 0))) :=
      (((isUnit_iff_ne_zero.mpr hm0).map C).map π).neg
    exact isUnit_of_mul_isUnit_left (h1 ▸ h2)
  have hu : IsUnit (aeval (π q) (derivative P)) := by
    have h1 : aeval (π q) (derivative P) = π (C 2) * π q := by
      rw [show π (C (2 : K)) = 2 from map_ofNat (π.comp C) 2]
      simp [P, one_add_one_eq_two]
    rw [h1]
    refine IsUnit.mul (((isUnit_iff_ne_zero.mpr two_ne_zero).map C).map π) ?_
    have h2 : IsUnit (π q ^ 2) := by
      have h3 : π q ^ 2 = aeval (π q) P + π X := by rw [hP]; ring
      rw [h3]
      exact hnil.isUnit_add_right_of_commute hX (Commute.all _ _)
    exact isUnit_pow_iff (by norm_num) |>.mp h2
  obtain ⟨y, ⟨-, hy⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero hnil hu
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [hP] at hy
  obtain ⟨g, hg⟩ : m ∣ p ^ 2 - X := (hπ _).mp (by rw [map_sub, map_pow]; exact hy)
  refine ⟨p, ?_⟩
  have h5 := congrArg (aeval A) hg
  rw [map_mul, Matrix.aeval_self_charpoly, zero_mul, map_sub, map_pow, aeval_X, pow_two] at h5
  exact sub_eq_zero.mp h5

/-- A symmetric invertible matrix has a symmetric square root. -/
theorem IsSymm.exists_mul_self_eq [IsAlgClosed K] [NeZero (2 : K)] {A : Matrix n n K}
    (hs : A.IsSymm) (hA : A.det ≠ 0) : ∃ S : Matrix n n K, S.IsSymm ∧ S * S = A := by
  obtain ⟨q, hq⟩ := exists_aeval_mul_self_eq hA
  exact ⟨_, by rw [IsSymm, transpose_aeval, hs], hq⟩

/-- The matrix need not be diagonalisable: a square root of a Jordan block of size 2. -/
example [IsAlgClosed K] [NeZero (2 : K)] : ∃ q : K[X],
    aeval !![(1 : K), 1; 0, 1] q * aeval !![(1 : K), 1; 0, 1] q = !![1, 1; 0, 1] :=
  exists_aeval_mul_self_eq (by simp)

/-- The determinant cannot be left out: a nilpotent Jordan block of size 2 has no square root. -/
example (S : Matrix (Fin 2) (Fin 2) K) : S * S ≠ !![0, 1; 0, 0] := fun h => by
  have he : ∀ i j, S i 0 * S 0 j + S i 1 * S 1 j = !![(0 : K), 1; 0, 0] i j := fun i j => by
    have h' := (Matrix.mul_apply (M := S) (N := S) (i := i) (k := j)).symm.trans (congrFun₂ h i j)
    rwa [Fin.sum_univ_two] at h'
  have h0 : S 0 0 * S 0 0 + S 0 1 * S 1 0 = 0 := he 0 0
  have h1 : S 0 0 * S 0 1 + S 0 1 * S 1 1 = 1 := he 0 1
  have h2 : S 1 0 * S 0 0 + S 1 1 * S 1 0 = 0 := he 1 0
  have h3 : S 1 0 * S 0 1 + S 1 1 * S 1 1 = 0 := he 1 1
  have h4 : S 1 0 = 0 := by linear_combination S 0 1 * h2 - S 1 0 * h1
  rw [h4, mul_zero, add_zero, mul_self_eq_zero] at h0
  rw [h4, zero_mul, zero_add, mul_self_eq_zero] at h3
  rw [h0, h3] at h1
  simp at h1

end Matrix
