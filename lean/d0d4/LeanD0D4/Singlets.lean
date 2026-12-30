/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CliffordVacuum
import LeanD0D4.Gamma

/-!
# The charge of a vacuum under gauge transformations

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

For an orthogonal complex structure `J` of the fermions there is a vacuum, a vector `ψ ≠ 0` which
all `θ(v) + i θ(J v)` annihilate, and a skew map that commutes with `J` acts on it by a number
(`IsCliffordRep.exists_vacuum`, `IsCliffordRep.cliffordBilin_vacuum` in `geomlib`). For the gauge
transformations and `J = M ⊗ 1` the number is `0`:

  * `trace_spin_comp_adAll`    the trace of `M ⊗ ad u` is `0`

So gauge invariant functions exist, and the hypothesis "on gauge invariants" of the theorems is not
empty.
-/

open Finset InnerProductSpace
open scoped Matrix

namespace LeanD0D4

variable {κ σ : Type*} [Fintype κ] [Fintype σ]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- The trace of `M ⊗ ad u` is `0`. -/
theorem trace_spin_comp_adAll (C : SkewBracket U) (M : Matrix σ σ ℝ) (u : U) :
    LinearMap.trace ℝ (Bos σ U) (spin M ∘L C.adAll u).toLinearMap = 0 := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (Pi.orthonormalBasis fun _ : σ => stdOrthonormalBasis ℝ U)]
  refine sum_eq_zero fun j _ => ?_
  change ⟪_, spin M (C.adAll u _)⟫_ℝ = 0
  rw [real_inner_comm, inner_spin]
  refine sum_eq_zero fun α _ => sum_eq_zero fun K _ => ?_
  rw [Pi.orthonormalBasis_apply, SkewBracket.adAll_apply]
  by_cases hK : K = j.1
  · subst hK
    by_cases hα : α = j.1
    · subst hα
      simp [C.inner_br_self_right]
    · simp [hα]
  · simp [hK]

end LeanD0D4
