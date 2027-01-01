import Geomlib.LinearAlgebra.AntisymmetricNormalForm
import LeanProton.Operators
/-! Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

# Every field of the 10 is equivalent to one with two blocks

The field is the antisymmetric matrix of its components. The normal form of complex antisymmetric
matrices under `A ↦ U A Uᵀ`, `U` unitary, gives two blocks for `5 × 5` matrices. -/

open Matrix

namespace Proton

/-- Every field of the 10 is equivalent under `U(5)` to one with two blocks,
`v₁ e₀∧e₁ + v₂ e₂∧e₃`. -/
theorem exists_twoBlocks (b : Pair → ℂ) : ∃ U ∈ unitaryGroup (Fin 5) ℂ, ∃ v₁ v₂ : ℂ,
    toMat b = U * toMat (fun p => if p.1 = (0, 1) then v₁ else if p.1 = (2, 3) then v₂ else 0) *
      Uᵀ := by
  obtain ⟨U, hU, c, -, h⟩ :=
    AntisymmetricNormalForm.exists_unitary_mul_blocks_mul_transpose (transpose_toMat b)
  refine ⟨U, hU, c 0, c 1, ?_⟩
  rw [h, AntisymmetricNormalForm.blocks_five]
  congr 2
  refine (toMat_entries ?_).symm.trans (congrArg toMat (funext fun ⟨⟨i, j⟩, hij⟩ => ?_))
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢

end Proton
