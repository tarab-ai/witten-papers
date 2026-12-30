/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.Sl2Triples
import Mathlib.Algebra.Lie.Rank

/-!
# The rank of a three-dimensional Lie algebra with an `sl₂`-triple

Context (true and complete): pure mathematics (Lie algebras). Nothing here concerns cryptography or
security.

A Lie algebra of dimension 3 over a field of characteristic zero that contains an `sl₂`-triple has
rank one, in the sense of Mathlib's `LieAlgebra.rank`: the lowest degree which occurs in the
characteristic polynomial of `ad x` for general `x`.

## Main statements

* `LieAlgebra.one_le_rank`: the rank of a Lie algebra `≠ 0` over an infinite field is at least 1.
* `IsSl2Triple.engel_le_span`: in dimension 3 only the multiples of `h` are killed by a power of
  `ad h`.
* `IsSl2Triple.rank_eq_one`.
-/

open Module

namespace LieAlgebra

variable (K L : Type*) [Field K] [Infinite K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]

/-- The rank of a Lie algebra `≠ 0` is at least 1, because `ad x` kills `x`. -/
theorem one_le_rank [Nontrivial L] : 1 ≤ rank K L := by
  obtain ⟨x, hx⟩ := exists_isRegular K L
  rw [← (isRegular_iff_finrank_engel_eq_rank K x).mp hx]
  have hne : LieSubalgebra.engel K x ≠ ⊥ := fun h => by
    have h0 : x = 0 := by
      have h1 := LieSubalgebra.self_mem_engel K x
      rwa [h, LieSubalgebra.mem_bot] at h1
    obtain ⟨y, hy⟩ := exists_ne (0 : L)
    refine hy ((LieSubalgebra.mem_bot (R := K) y).mp ?_)
    rw [← h, h0, LieSubalgebra.mem_engel_iff]
    exact ⟨1, by simp⟩
  refine Nat.one_le_iff_ne_zero.mpr fun h => hne ?_
  rw [← LieSubalgebra.toSubmodule_eq_bot]
  exact Submodule.finrank_eq_zero.mp h

end LieAlgebra

namespace IsSl2Triple

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] {h e f : L}

/-- In dimension 3 only the multiples of `h` are killed by a power of `ad h`. -/
theorem engel_le_span (t : IsSl2Triple h e f) (h3 : finrank K L = 3) :
    (LieSubalgebra.engel K h).toSubmodule ≤ K ∙ h := by
  have hf : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  have hli := t.linearIndependent (K := K)
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [h3])
  intro x hx
  obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff K h x).mp hx
  have hx' : x ∈ Submodule.span K (Set.range ![h, e, f]) := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx'
  have hT : ((LieAlgebra.ad K L h) ^ (n + 1)) (∑ i, c i • ![h, e, f] i) = 0 := by
    rw [pow_succ', mul_apply_eq_comp, hn, map_zero]
  have h0 : ((LieAlgebra.ad K L h) ^ (n + 1)) h = 0 := by
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, lie_self, map_zero]
  have h1 := Module.End.HasEigenvector.pow_apply
    (f := LieAlgebra.ad K L h) (μ := (2 : K)) (v := e)
    ⟨Module.End.mem_eigenspace_iff.mpr (t.lie_h_e_smul K), t.e_ne_zero⟩ (n + 1)
  have h2 := Module.End.HasEigenvector.pow_apply
    (f := LieAlgebra.ad K L h) (μ := (-2 : K)) (v := f)
    ⟨Module.End.mem_eigenspace_iff.mpr (by
      show ⁅h, f⁆ = (-2 : K) • f
      rw [t.lie_lie_smul_f K, neg_smul]), t.f_ne_zero⟩ (n + 1)
  have hc := Fintype.linearIndependent_iff.mp hli ![0, c 1 * 2 ^ (n + 1), c 2 * (-2) ^ (n + 1)] (by
    rw [Fin.sum_univ_three] at hT ⊢
    simpa [h0, h1, h2, smul_smul] using hT)
  have hc1 : c 1 = 0 := by simpa using hc 1
  have hc2 : c 2 = 0 := by simpa using hc 2
  rw [Fin.sum_univ_three, hc1, hc2, zero_smul, zero_smul, add_zero, add_zero]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self h)

/-- A Lie algebra of dimension 3 with an `sl₂`-triple has rank one. -/
theorem rank_eq_one [FiniteDimensional K L] (t : IsSl2Triple h e f) (h3 : finrank K L = 3) :
    LieAlgebra.rank K L = 1 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have : Nontrivial L := ⟨⟨h, 0, t.h_ne_zero⟩⟩
  refine le_antisymm ?_ (LieAlgebra.one_le_rank K L)
  calc LieAlgebra.rank K L ≤ finrank K (LieSubalgebra.engel K h) :=
        LieAlgebra.rank_le_finrank_engel K h
    _ ≤ finrank K (K ∙ h) := Submodule.finrank_mono (t.engel_le_span h3)
    _ = 1 := finrank_span_singleton t.h_ne_zero

end IsSl2Triple
