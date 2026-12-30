/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.Sl2Weights
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Representations of an `sl₂`-triple without invariant vectors

Let `(h, e, f)` be an `sl₂`-triple in a Lie algebra `L` over a field of characteristic zero, and `M`
a finite-dimensional representation of `L`. The weights of `h` on `M` are integers. If no vector
`≠ 0` is killed by `e` and `f`, then highest vectors have weights `≥ 1`, and `e` maps the space of
weight `m - 2` onto the space of weight `m` for all `m ≥ 0`.

## Main statements

* `IsSl2Triple.sl2Relations_toEnd`: Mathlib's `IsSl2Triple` and the relations `Sl2Relations` between
  the operators on `M`.
* `IsSl2Triple.exists_int_eq_of_lie_h`: the weights are integers.
* `IsSl2Triple.exists_pos_nat_eq_of_lie_h`, `IsSl2Triple.exists_lie_e_eq`: the statements about
  representations without invariant vectors.
* `IsSl2Triple.linearIndependent`, `IsSl2Triple.three_le_finrank`.
-/

open LieModule

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace IsSl2Triple

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M]
  [Module K M] [LieRingModule L M] [LieModule K L M] {h e f : L}

variable (K M) in
omit [CharZero K] in
/-- The operators of an `sl₂`-triple on a representation satisfy the relations of `sl₂`. -/
theorem sl2Relations_toEnd (t : IsSl2Triple h e f) :
    Sl2Relations (toEnd K L M h) (toEnd K L M e) (toEnd K L M f) where
  e_mul_f := by rw [← t.lie_e_f, LieHom.map_lie]; rfl
  h_mul_e := by
    have h1 := congrArg (toEnd K L M) t.lie_h_e_nsmul
    rw [LieHom.map_lie, map_nsmul] at h1
    exact h1
  h_mul_f := by
    have h1 := congrArg (toEnd K L M) t.lie_h_f_nsmul
    rw [LieHom.map_lie, map_neg, map_nsmul] at h1
    exact h1

/-- An `sl₂`-triple is linearly independent. -/
theorem linearIndependent (t : IsSl2Triple h e f) : LinearIndependent K ![h, e, f] := by
  let T := LieAlgebra.ad K L h
  refine Module.End.eigenvectors_linearIndependent' T (![0, 2, -2] : Fin 3 → K) (fun i j hij => ?_)
    ![h, e, f] fun i => ?_
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij
  · fin_cases i
    · exact ⟨Module.End.mem_eigenspace_iff.mpr (by simp [T]), t.h_ne_zero⟩
    · exact ⟨Module.End.mem_eigenspace_iff.mpr (t.lie_h_e_smul K), t.e_ne_zero⟩
    · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, t.f_ne_zero⟩
      show ⁅h, f⁆ = (-2 : K) • f
      rw [t.lie_lie_smul_f K, neg_smul]

variable (K) in
/-- A Lie algebra with an `sl₂`-triple has dimension at least 3. -/
theorem three_le_finrank [FiniteDimensional K L] (t : IsSl2Triple h e f) :
    3 ≤ Module.finrank K L := by
  simpa using (t.linearIndependent (K := K)).fintype_card_le_finrank

variable [FiniteDimensional K M]

/-- If no vector `≠ 0` is killed by `e` and `f`, the weight of a highest vector is at least 1. -/
theorem exists_pos_nat_eq_of_lie_h (t : IsSl2Triple h e f)
    (hc : ∀ q : M, ⁅e, q⁆ = 0 → ⁅f, q⁆ = 0 → q = 0) {a : M} {μ : K} (ha : a ≠ 0)
    (h1 : ⁅h, a⁆ = μ • a) (h2 : ⁅e, a⁆ = 0) : ∃ n : ℕ, 1 ≤ n ∧ μ = n := by
  have P : t.HasPrimitiveVectorWith a μ := ⟨ha, h1, h2⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  refine ⟨n, Nat.one_le_iff_ne_zero.mpr fun h0 => ha (hc a h2 ?_), hn⟩
  have h3 := P.pow_toEnd_f_eq_zero_of_eq_nat hn
  rw [h0, zero_add, pow_one] at h3
  exact h3

/-- The weights of a finite-dimensional representation are integers. -/
theorem exists_int_eq_of_lie_h (t : IsSl2Triple h e f) {b : M} {μ : K} (hb : b ≠ 0)
    (h1 : ⁅h, b⁆ = μ • b) : ∃ m : ℤ, μ = m := by
  let E := toEnd K L M e
  have hex : ∃ k, (E ^ k) b = 0 := by
    by_contra hne
    push Not at hne
    refine (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => μ + 2 * k) (fun j k hjk => ?_)
      fun k => ?_) (Module.End.finite_hasEigenvalue (toEnd K L M h))
    · simpa using hjk
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (t.lie_h_pow_toEnd_e h1 k), hne k⟩
  obtain ⟨k, h2, h3⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => (E ^ k) b = 0)
    hb hex
  have P : t.HasPrimitiveVectorWith ((E ^ k) b) (μ + 2 * k) :=
    ⟨h2, t.lie_h_pow_toEnd_e h1 k, by rw [lie_e_pow_toEnd_e]; exact h3⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  exact ⟨n - 2 * k, by push_cast; linear_combination hn⟩

/-- In finite dimension the weights are bounded. -/
theorem _root_.Sl2Relations.exists_boundedWeights (T : Module.End K M) :
    ∃ d, Sl2Relations.BoundedWeights T d := by
  have h1 : {m : ℤ | T.HasEigenvalue (m : K)}.Finite :=
    T.finite_hasEigenvalue.preimage Int.cast_injective.injOn
  obtain ⟨d, hd⟩ := (h1.image Int.natAbs).bddAbove
  refine ⟨d, fun m hm => ?_⟩
  by_contra h0
  have h2 : m.natAbs ≤ d := hd ⟨m, h0, rfl⟩
  rw [Int.abs_eq_natAbs] at hm
  omega

/-- If no vector `≠ 0` is killed by `e` and `f`, all vectors of a weight `m ≥ 0` are in the image of
`e`. -/
theorem exists_lie_e_eq (t : IsSl2Triple h e f) (hc : ∀ q : M, ⁅e, q⁆ = 0 → ⁅f, q⁆ = 0 → q = 0)
    {b : M} {m : ℤ} (hm : 0 ≤ m) (h1 : ⁅h, b⁆ = (m : K) • b) :
    ∃ ξ : M, ⁅h, ξ⁆ = ((m - 2 : ℤ) : K) • ξ ∧ ⁅e, ξ⁆ = b := by
  obtain ⟨d, hd⟩ := Sl2Relations.exists_boundedWeights (toEnd K L M h)
  obtain ⟨ξ, hξ, p, hp, hfp, hbp⟩ := (t.sl2Relations_toEnd K M).exists_eq_add hd
    (Sl2Relations.mem_weightSpace.mpr h1)
  have hp0 : p = 0 := by
    by_contra h0
    have h2 : ⁅-h, p⁆ = ((-m : ℤ) : K) • p := by
      rw [neg_lie, show ⁅h, p⁆ = (m : K) • p from Sl2Relations.mem_weightSpace.mp hp]
      push_cast; rw [neg_smul]
    obtain ⟨n, hn, hn'⟩ := t.symm.exists_pos_nat_eq_of_lie_h (fun q h3 h4 => hc q h4 h3) h0 h2 hfp
    have h3 : -m = (n : ℤ) := by exact_mod_cast hn'
    omega
  exact ⟨ξ, Sl2Relations.mem_weightSpace.mp hξ, by rw [hbp, hp0, add_zero]; rfl⟩

end IsSl2Triple
