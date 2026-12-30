/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Finitely many involutions in a commutative Artinian ring

A commutative Artinian ring in which 2 is invertible has finitely many elements `c` with `c² = 1`:
they are the elements `2 e - 1` with `e` idempotent, and the idempotents correspond to the open and
closed subsets of the finite spectrum.

## Main statements

* `IsArtinianRing.finite_setOf_mul_self_eq_one`.
* `Matrix.finite_setOf_commute_mul_self_eq_one`: if the matrices that commute with a set `S` commute
  with each other, then finitely many of them have the square 1.
-/

/-- A commutative Artinian ring in which 2 is invertible has finitely many elements with the
square 1. -/
theorem IsArtinianRing.finite_setOf_mul_self_eq_one {R : Type*} [CommRing R] [IsArtinianRing R]
    [Invertible (2 : R)] : {c : R | c * c = 1}.Finite := by
  have : Finite {e : R // IsIdempotentElem e} :=
    Finite.of_equiv _ (PrimeSpectrum.isIdempotentElemEquivClopens (R := R)).toEquiv.symm
  refine (Set.finite_range fun e : {e : R // IsIdempotentElem e} => 2 * e.1 - 1).subset ?_
  intro c hc
  have h2 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  refine ⟨⟨⅟2 * (1 + c), ?_⟩, ?_⟩
  · show ⅟2 * (1 + c) * (⅟2 * (1 + c)) = ⅟2 * (1 + c)
    have h1 : c * c = 1 := hc
    linear_combination (⅟2 * ⅟2) * h1 + ⅟2 * (1 + c) * h2
  · show 2 * (⅟2 * (1 + c)) - 1 = c
    linear_combination (1 + c) * h2

/-- If the matrices that commute with a set `S` commute with each other, then finitely many of them
have the square 1. -/
theorem Matrix.finite_setOf_commute_mul_self_eq_one {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [NeZero (2 : K)] (S : Set (Matrix n n K))
    (h : ∀ a b, (∀ s ∈ S, a * s = s * a) → (∀ s ∈ S, b * s = s * b) → a * b = b * a) :
    {c : Matrix n n K | (∀ s ∈ S, c * s = s * c) ∧ c * c = 1}.Finite := by
  let E := Subalgebra.centralizer K S
  have hE : ∀ a, a ∈ E ↔ ∀ s ∈ S, a * s = s * a := fun a =>
    ⟨fun ha s hs => (Subalgebra.mem_centralizer_iff K |>.mp ha s hs).symm,
      fun ha => Subalgebra.mem_centralizer_iff K |>.mpr fun s hs => (ha s hs).symm⟩
  let _ : CommRing E := { (inferInstance : Ring E) with
    mul_comm := fun a b => Subtype.ext (h _ _ ((hE _).mp a.2) ((hE _).mp b.2)) }
  have : IsArtinianRing E := IsArtinianRing.of_finite K E
  let _ : Invertible (2 : E) :=
    { invOf := algebraMap K E 2⁻¹
      invOf_mul_self := by
        rw [← map_ofNat (algebraMap K E) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
      mul_invOf_self := by
        rw [← map_ofNat (algebraMap K E) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one] }
  refine ((IsArtinianRing.finite_setOf_mul_self_eq_one (R := E)).image Subtype.val).subset ?_
  rintro c ⟨hc, hcc⟩
  exact ⟨⟨c, (hE c).mpr hc⟩, Subtype.ext hcc, rfl⟩

/-- Finitely many diagonal matrices have the square 1. -/
example : {c : Matrix (Fin 3) (Fin 3) ℚ | (∀ s ∈ Set.range (Matrix.diagonal (n := Fin 3)),
    c * s = s * c) ∧ c * c = 1}.Finite := by
  refine Matrix.finite_setOf_commute_mul_self_eq_one _ fun a b ha hb => ?_
  have hd : ∀ a : Matrix (Fin 3) (Fin 3) ℚ, (∀ s ∈ Set.range (Matrix.diagonal (n := Fin 3)),
      a * s = s * a) → ∃ d, a = Matrix.diagonal d := fun a ha => by
    refine ⟨fun i => a i i, Matrix.ext fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    · have h1 := congrFun (congrFun (ha _ ⟨Pi.single j 1, rfl⟩) i) j
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, hij] using h1
  obtain ⟨d, rfl⟩ := hd a ha
  exact ha _ (by obtain ⟨d', rfl⟩ := hd b hb; exact ⟨d', rfl⟩)
